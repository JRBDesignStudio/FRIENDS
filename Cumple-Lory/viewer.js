(() => {
  "use strict";
  const $ = id => document.getElementById(id);
  const canvas = $("view"), shell = $("shell");
  const DEG = Math.PI/180, CORE = 496, PAD = 2, SLOT = 512;
  const levels = {mid:{x:12,y:6},high:{x:24,y:12}};
  const panorama = Object.freeze({...window.JRB_PANORAMA,local:false});
  if(!panorama.title||!panorama.path||!panorama.base||!panorama.download)throw Error("Missing panorama configuration");
  let source = panorama, baseReady = false, yaw=0,pitch=-.06,fov=70*DEG,forceHigh=false;
  let cpu=null,cpuBase=null,cpuTiles={mid:[],high:[]},cpuFrame=null,cpuSettle=0;
  let gl,program,buffer,baseTex,atlasTex,lookupTextures={},lookupData={},atlasSize,cols,capacity;
  let residents=new Map(),pending=new Map(),failed=new Set(),wanted=[],wantedSet=new Set(),generation=0,serial=0;
  let renderQueued=false,updateTimer=0,toastTimer=0,immersive=false,localURL=null;
  let motionEnabled=false,motionPending=false,motionReading=null,motionAnchor=null;
  let motionTimeout=0,motionSettle=0,lastMotionTile=0,lastMotionRender=0;
  const MAX_REQUESTS=6;
  const clamp=(x,a,b)=>Math.min(b,Math.max(a,x));
  const lonWrap=x=>((x+Math.PI)%(2*Math.PI)+2*Math.PI)%(2*Math.PI)-Math.PI;
  const aspect=()=>Math.max(0.2,canvas.clientWidth/Math.max(1,canvas.clientHeight));
  const hfov=()=>2*Math.atan(Math.tan(fov/2)*aspect());
  const key=(level,x,y)=>level+":"+x+":"+y;
  const serverTileURL=(l,x,y)=>source.path+l+"/"+x+"_"+y+".jpg";
  const pause=(fn,t)=>setTimeout(fn,t);
  const vs=`
    attribute vec2 position;
    varying vec2 screen;
    void main(){screen=position;gl_Position=vec4(position,0.0,1.0);}
  `;
  const fs=`
    precision highp float;
    varying vec2 screen;
    uniform sampler2D baseImage;
    uniform sampler2D atlas;
    uniform sampler2D mapMid;
    uniform sampler2D mapHigh;
    uniform vec3 forward;
    uniform vec3 rightward;
    uniform vec3 upward;
    uniform vec2 lens;
    uniform float columns;
    uniform float atlasSize;
    const float PI=3.141592653589793;
    vec4 tile(sampler2D mapping,vec2 grid,vec2 uv){
      vec2 q=uv*grid;
      vec2 cell=min(floor(q),grid-vec2(1.0));
      float slot=floor(texture2D(mapping,(cell+0.5)/grid).r*255.0+0.5)-1.0;
      if(slot<0.0) return vec4(0.0);
      vec2 start=vec2(mod(slot,columns),floor(slot/columns))*512.0;
      vec2 atlasUV=(start+vec2(2.0)+(q-cell)*496.0)/atlasSize;
      return vec4(texture2D(atlas,atlasUV).rgb,1.0);
    }
    void main(){
      vec3 d=normalize(forward+screen.x*lens.x*rightward+screen.y*lens.y*upward);
      vec2 uv=vec2(fract(atan(d.x,d.z)/(2.0*PI)+0.5),clamp(0.5-asin(clamp(d.y,-1.0,1.0))/PI,0.0,0.999999));
      vec3 c=texture2D(baseImage,uv).rgb;
      vec4 m=tile(mapMid,vec2(12.0,6.0),uv);
      c=mix(c,m.rgb,m.a);
      vec4 h=tile(mapHigh,vec2(24.0,12.0),uv);
      c=mix(c,h.rgb,h.a);
      gl_FragColor=vec4(c,1.0);
    }
  `;
  function compile(type,code){
    const s=gl.createShader(type);gl.shaderSource(s,code);gl.compileShader(s);
    if(!gl.getShaderParameter(s,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(s));
    return s;
  }
  function makeTex(filter){
    const t=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,t);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,filter);
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,filter);
    return t;
  }
  const U={};
  function initGL(){
    gl=canvas.getContext("webgl",{alpha:false,antialias:false,premultipliedAlpha:false,depth:false,preserveDrawingBuffer:false}) || canvas.getContext("experimental-webgl");
    if(!gl)throw Error("WebGL not supported");
    const vert=compile(gl.VERTEX_SHADER,vs),frag=compile(gl.FRAGMENT_SHADER,fs);
    program=gl.createProgram();gl.attachShader(program,vert);gl.attachShader(program,frag);gl.linkProgram(program);
    if(!gl.getProgramParameter(program,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(program));
    gl.useProgram(program);
    for(const n of ["baseImage","atlas","mapMid","mapHigh","forward","rightward","upward","lens","columns","atlasSize"])U[n]=gl.getUniformLocation(program,n);
    buffer=gl.createBuffer();gl.bindBuffer(gl.ARRAY_BUFFER,buffer);gl.bufferData(gl.ARRAY_BUFFER,new Float32Array([-1,-1,1,-1,-1,1, -1,1,1,-1,1,1]),gl.STATIC_DRAW);
    const p=gl.getAttribLocation(program,"position");gl.enableVertexAttribArray(p);gl.vertexAttribPointer(p,2,gl.FLOAT,false,0,0);
    gl.pixelStorei(gl.UNPACK_FLIP_Y_WEBGL,false);gl.pixelStorei(gl.UNPACK_ALIGNMENT,1);
    gl.disable(gl.DEPTH_TEST);gl.disable(gl.BLEND);
    gl.activeTexture(gl.TEXTURE0);baseTex=makeTex(gl.LINEAR);
    gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,1,1,0,gl.RGBA,gl.UNSIGNED_BYTE,new Uint8Array([25,31,32,255]));
    gl.activeTexture(gl.TEXTURE1);atlasTex=makeTex(gl.LINEAR);
    const max=gl.getParameter(gl.MAX_TEXTURE_SIZE);
    const mobile=matchMedia("(pointer:coarse)").matches;
    atlasSize=Math.floor(Math.min(max,mobile?3072:4096)/SLOT)*SLOT;
    if(atlasSize<1024)throw Error("Texture limit too low");
    gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,atlasSize,atlasSize,0,gl.RGBA,gl.UNSIGNED_BYTE,null);
    if(gl.getError()!==gl.NO_ERROR)throw Error("Unable to allocate image tile buffer");
    cols=atlasSize/SLOT;capacity=cols*cols;
    for(const [i,name] of ["mid","high"].entries()){
      const l=levels[name];gl.activeTexture(gl.TEXTURE2+i);
      lookupTextures[name]=makeTex(gl.NEAREST);lookupData[name]=new Uint8Array(l.x*l.y*4);
      gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,l.x,l.y,0,gl.RGBA,gl.UNSIGNED_BYTE,lookupData[name]);
    }
    gl.uniform1i(U.baseImage,0);gl.uniform1i(U.atlas,1);gl.uniform1i(U.mapMid,2);gl.uniform1i(U.mapHigh,3);
    gl.uniform1f(U.columns,cols);gl.uniform1f(U.atlasSize,atlasSize);
  }
  // GPU-independent renderer. Uses the same padded tile pyramid, spherical
  // camera, and cache; lower raster density while dragging keeps it responsive.
  function initCPU(){
    gl=null;program=null;capacity=42;
    const output=document.createElement("canvas");
    output.id="softwareView";output.setAttribute("aria-hidden","true");
    output.style.cssText="position:absolute;inset:0;width:100%;height:100%;pointer-events:none;opacity:0;transition:opacity .2s";
    canvas.before(output);canvas.style.opacity="0";
    const context=output.getContext("2d",{alpha:false});
    if(!context)throw Error("Canvas renderer unavailable");
    cpu={output,context};
  }
  function pixels(img){
    const c=document.createElement("canvas");c.width=img.naturalWidth||img.width;c.height=img.naturalHeight||img.height;
    const ctx=c.getContext("2d",{willReadFrequently:true});ctx.drawImage(img,0,0);
    const data=ctx.getImageData(0,0,c.width,c.height);
    return {w:c.width,h:c.height,bytes:data.data,words:new Uint32Array(data.data.buffer)};
  }
  function drawCPU(){
    if(!cpuBase||!baseReady)return;
    const moving=canvas.classList.contains("dragging")||canvas.classList.contains("motion-moving");
    const a=aspect(),dpr=Math.min(window.devicePixelRatio||1,1.5);
    const maxPixels=moving?350000:1450000;
    const scale=Math.min(dpr,Math.sqrt(maxPixels/Math.max(1,canvas.clientWidth*canvas.clientHeight)));
    const w=Math.max(1,Math.round(canvas.clientWidth*scale)),h=Math.max(1,Math.round(canvas.clientHeight*scale));
    if(cpu.output.width!==w||cpu.output.height!==h||!cpuFrame){
      cpu.output.width=w;cpu.output.height=h;cpuFrame=cpu.context.createImageData(w,h);
    }
    const out=new Uint32Array(cpuFrame.data.buffer),f=forward(),
      sy=Math.sin(yaw),cy=Math.cos(yaw),sp=Math.sin(pitch),cp=Math.cos(pitch),
      tangent=Math.tan(fov/2),tx=tangent*a,invPi=1/Math.PI;
    const high=cpuTiles.high,mid=cpuTiles.mid,b=cpuBase;
    for(let row=0,i=0;row<h;row++){
      const v=(1-(row+.5)*2/h)*tangent,fx=f[0]-v*sy*sp,fy=f[1]+v*cp,fz=f[2]-v*cy*sp;
      for(let col=0;col<w;col++,i++){
        const u=((col+.5)*2/w-1)*tx,dx=fx+u*cy,dz=fz-u*sy;
        let x=Math.atan2(dx,dz)*.5*invPi+.5;
        if(x>=1)x-=1;if(x<0)x+=1;
        const y=Math.min(.999999,Math.max(0,.5-Math.atan2(fy,Math.hypot(dx,dz))*invPi));
        let qx=x*24,qy=y*12,ix=Math.floor(qx),iy=Math.floor(qy);
        let p=high[iy*24+ix],px,py;
        if(!p){qx=x*12;qy=y*6;ix=Math.floor(qx);iy=Math.floor(qy);p=mid[iy*12+ix];}
        if(p){px=PAD+(qx-ix)*CORE-.5;py=PAD+(qy-iy)*CORE-.5;}
        else{p=b;px=x*b.w-.5;py=y*b.h-.5;}
        const sx=Math.max(0,Math.min(p.w-1,px)),sY=Math.max(0,Math.min(p.h-1,py));
        if(moving){out[i]=p.words[Math.round(sY)*p.w+Math.round(sx)];continue;}
        const x0=Math.floor(sx),y0=Math.floor(sY),x1=Math.min(p.w-1,x0+1),y1=Math.min(p.h-1,y0+1);
        const ax=sx-x0,ay=sY-y0,wa=(1-ax)*(1-ay),wb=ax*(1-ay),wc=(1-ax)*ay,wd=ax*ay;
        const aa=p.words[y0*p.w+x0],bb=p.words[y0*p.w+x1],cc=p.words[y1*p.w+x0],dd=p.words[y1*p.w+x1];
        const r=(wa*(aa&255)+wb*(bb&255)+wc*(cc&255)+wd*(dd&255)+.5)|0;
        const g=(wa*((aa>>>8)&255)+wb*((bb>>>8)&255)+wc*((cc>>>8)&255)+wd*((dd>>>8)&255)+.5)|0;
        const blue=(wa*((aa>>>16)&255)+wb*((bb>>>16)&255)+wc*((cc>>>16)&255)+wd*((dd>>>16)&255)+.5)|0;
        out[i]=(255<<24)|(blue<<16)|(g<<8)|r;
      }
    }
    cpu.context.putImageData(cpuFrame,0,0);
  }
  function rectResize(){
    if(!gl&&!cpu)return;
    const r=canvas.getBoundingClientRect(),dpr=Math.min(window.devicePixelRatio||1,2);
    const w=Math.max(1,Math.floor(r.width*dpr)),h=Math.max(1,Math.floor(r.height*dpr));
    if(canvas.width!==w||canvas.height!==h){canvas.width=w;canvas.height=h;if(gl)gl.viewport(0,0,w,h);}
    requestDraw();scheduleTiles();
  }
  function forward(){
    const cp=Math.cos(pitch);return [Math.sin(yaw)*cp,Math.sin(pitch),Math.cos(yaw)*cp];
  }
  function requestDraw(){
    if(renderQueued||(!gl&&!cpu))return;renderQueued=true;
    requestAnimationFrame(()=>{renderQueued=false;draw();});
  }
  function draw(){
    if(cpu)drawCPU();else if(gl&&program){
    const f=forward(),r=[Math.cos(yaw),0,-Math.sin(yaw)],u=[-Math.sin(yaw)*Math.sin(pitch),Math.cos(pitch),-Math.cos(yaw)*Math.sin(pitch)];
    gl.useProgram(program);gl.uniform3fv(U.forward,f);gl.uniform3fv(U.rightward,r);gl.uniform3fv(U.upward,u);
    const tangent=Math.tan(fov/2);gl.uniform2f(U.lens,tangent*aspect(),tangent);
    gl.drawArrays(gl.TRIANGLES,0,6);}
    const heading=((Math.round(yaw/DEG)%360)+360)%360;$("heading").textContent=heading+"°";
    $("needle").style.transform="rotate("+heading+"deg)";
    $("zoomIn").disabled=fov<=16.1*DEG;$("zoomOut").disabled=fov>=99.9*DEG;
  }
  function image(url){return new Promise((resolve,reject)=>{const i=new Image();i.decoding="async";i.onload=()=>resolve(i);i.onerror=()=>reject(Error("Image could not be loaded"));i.src=url;});}
  function uploadBase(img){
    if(cpu){cpuBase=pixels(img);return;}
    gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,baseTex);
    gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,img);
    if(gl.getError()!==gl.NO_ERROR)throw Error("Base image texture upload failed");
  }
  function updateLookup(level){
    const l=levels[level];gl.activeTexture(level==="mid"?gl.TEXTURE2:gl.TEXTURE3);
    gl.bindTexture(gl.TEXTURE_2D,lookupTextures[level]);
    gl.texSubImage2D(gl.TEXTURE_2D,0,0,0,l.x,l.y,gl.RGBA,gl.UNSIGNED_BYTE,lookupData[level]);
  }
  function clearTiles(){
    generation++;residents.clear();pending.clear();failed.clear();wanted=[];wantedSet.clear();
    if(cpu){cpuTiles={mid:[],high:[]};cpuBase=null;}else for(const level of ["mid","high"]){lookupData[level].fill(0);updateLookup(level);}
  }
  function setLookup(level,x,y,slot){const d=lookupData[level],l=levels[level],p=(y*l.x+x)*4;d[p]=slot+1;d[p+3]=255;updateLookup(level);}
  function erase(res){if(cpu)cpuTiles[res.level][res.y*levels[res.level].x+res.x]=null;else setLookup(res.level,res.x,res.y,-1);residents.delete(res.id);}
  function allocate(){
    const occupied=new Set([...residents.values()].map(r=>r.slot));
    for(let i=0;i<capacity;i++)if(!occupied.has(i))return i;
    let choose=null;
    for(const r of residents.values())if(!wantedSet.has(r.id)&&(!choose||r.last<choose.last))choose=r;
    if(!choose)return -1;
    const slot=choose.slot;erase(choose);return slot;
  }
  function storeTile(t,img){
    const slot=allocate();if(slot<0)return;
    if(cpu){cpuTiles[t.level][t.y*levels[t.level].x+t.x]=pixels(img);residents.set(t.id,{...t,slot,last:++serial});requestDraw();return;}
    gl.activeTexture(gl.TEXTURE1);gl.bindTexture(gl.TEXTURE_2D,atlasTex);
    gl.texSubImage2D(gl.TEXTURE_2D,0,(slot%cols)*SLOT,Math.floor(slot/cols)*SLOT,gl.RGBA,gl.UNSIGNED_BYTE,img);
    if(gl.getError()!==gl.NO_ERROR){failed.add(t.id);return;}
    residents.set(t.id,{...t,slot,last:++serial});setLookup(t.level,t.x,t.y,slot);requestDraw();
  }
  function candidates(level){
    const g=levels[level],f=forward(),diag=Math.atan(Math.tan(fov/2)*Math.sqrt(1+aspect()*aspect()));
    const extra=0.5*Math.hypot(2*Math.PI/g.x,Math.PI/g.y)+3*DEG;
    const threshold=Math.cos(Math.min(Math.PI,diag+extra));
    const all=[];
    for(let y=0;y<g.y;y++){
      const lat=Math.PI*(.5-(y+.5)/g.y),cs=Math.cos(lat),sy=Math.sin(lat);
      for(let x=0;x<g.x;x++){
        const lng=2*Math.PI*((x+.5)/g.x-.5);
        const dot=f[0]*Math.sin(lng)*cs+f[1]*sy+f[2]*Math.cos(lng)*cs;
        if(dot>=threshold)all.push({id:key(level,x,y),level,x,y,dot});
      }
    }
    return all.sort((a,b)=>b.dot-a.dot);
  }
  function wantsHigh(){
    // Request full-detail tiles when screen pixel density or magnification benefits from them.
    return source.width>4096&&(forceHigh||canvas.width/Math.max(.1,hfov())>650||fov<58*DEG);
  }
  function updateWanted(){
    if((!gl&&!cpu)||!baseReady)return;
    const hi=wantsHigh(),mid=candidates("mid"),high=hi?candidates("high"):[];
    const budget=Math.max(3,capacity-3);
    const m=Math.min(mid.length,hi?Math.max(3,Math.ceil(budget*.28)):budget);
    wanted=[...mid.slice(0,m),...high.slice(0,Math.max(0,budget-m))];
    wantedSet=new Set(wanted.map(t=>t.id));
    for(const t of wanted){const r=residents.get(t.id);if(r)r.last=++serial;}
    // Previously loaded high tiles remain visible until evicted, avoiding flicker.
    pump();status();
  }
  function scheduleTiles(){clearTimeout(updateTimer);updateTimer=pause(updateWanted,95);}
  function localTile(t){
    const g=levels[t.level],c=document.createElement("canvas");c.width=c.height=CORE+PAD*2;
    const ctx=c.getContext("2d",{alpha:false});
    ctx.imageSmoothingEnabled=true;ctx.imageSmoothingQuality="high";
    const im=source.img,W=g.x*CORE,H=g.y*CORE,x=PAD-t.x*CORE,y=PAD-t.y*CORE;
    // Drawing on a small clipped canvas keeps the full source unmodified and wraps longitude.
    for(const xo of [x-W,x,x+W])if(xo<c.width&&xo+W>0){
      ctx.drawImage(im,xo,y,W,H);
      if(y>0)ctx.drawImage(im,0,0,im.naturalWidth,1,xo,0,W,y);
      if(y+H<c.height)ctx.drawImage(im,0,im.naturalHeight-1,im.naturalWidth,1,xo,y+H,W,c.height-y-H);
    }
    return c;
  }
  function pump(){
    if(!baseReady)return;
    while(pending.size<MAX_REQUESTS){
      const t=wanted.find(t=>!residents.has(t.id)&&!pending.has(t.id)&&!failed.has(t.id));
      if(!t)break;
      const gen=generation;pending.set(t.id,gen);
      const task=source.local?Promise.resolve().then(()=>localTile(t)):image(serverTileURL(t.level,t.x,t.y));
      task.then(img=>{
        if(gen!==generation)return;
        pending.delete(t.id);
        if(wantedSet.has(t.id)&&!residents.has(t.id))storeTile(t,img);
        pump();status();
      }).catch(e=>{
        if(gen!==generation)return;
        pending.delete(t.id);failed.add(t.id);pump();status();
      });
    }
  }
  function status(){
    if(!baseReady){$("detailStatus").textContent="Loading image…";return;}
    const active=wanted.filter(t=>!residents.has(t.id)&&!failed.has(t.id)).length;
    const high=[...residents.values()].some(r=>r.level==="high"&&wantedSet.has(r.id));
    $("detailStatus").textContent=active?"Loading detail…":high?"Full-detail tiles":source.width>4096?"Adaptive detail":"Original detail";
  }
  function resetView(){
    yaw=lonWrap((source.initialYaw||0)*DEG);pitch=clamp((source.initialPitch??-3.1513)*DEG,-Math.PI/2+.012,Math.PI/2-.012);fov=Math.min(82*DEG,2*Math.atan(Math.tan((source.initialHorizontalFov||94)*DEG/2)/aspect()));fov=clamp(fov,16*DEG,100*DEG);
    motionReanchor();requestDraw();scheduleTiles();
  }
  function changeView(dy,dp){yaw=lonWrap(yaw+dy);pitch=clamp(pitch+dp,-Math.PI/2+.012,Math.PI/2-.012);motionReanchor();requestDraw();scheduleTiles();}
  function zoom(factor){fov=clamp(fov*factor,16*DEG,100*DEG);requestDraw();scheduleTiles();dismissHint();}
  function dismissHint(){$("hint").classList.add("hide");}
  function toast(message){clearTimeout(toastTimer);$("toast").textContent=message;$("toast").hidden=false;toastTimer=pause(()=>$("toast").hidden=true,4200);}
  async function showSource(s, useHash=false){
    source=s;baseReady=false;clearTiles();$("loading").hidden=false;$("error").hidden=true;canvas.classList.remove("ready");if(cpu)cpu.output.style.opacity="0";
    $("photoTitle").textContent=s.title;$("photoMeta").textContent=s.meta;$("kind").textContent=s.local?"LOCAL 360° PHOTO":"360° PHOTO";
    $("resolution").textContent=s.width.toLocaleString()+" × "+s.height.toLocaleString();
    $("download").href=s.download;$("download").download=s.filename||"panorama.jpg";$("share").disabled=s.local;
    $("poster").src=s.local?s.download:s.base;$("flatLink").href=s.download;
    document.title="JRB 360° Viewer — "+s.title;
    status();resetView();
    try{
      let b;
      if(s.local){
        b=document.createElement("canvas");b.width=2048;b.height=1024;
        const ctx=b.getContext("2d",{alpha:false});ctx.imageSmoothingQuality="high";ctx.drawImage(s.img,0,0,b.width,b.height);
      }else b=await image(s.base);
      if(source!==s)return;
      uploadBase(b);baseReady=true;$("loading").hidden=true;canvas.classList.add("ready");if(cpu)cpu.output.style.opacity="1";
      if(useHash){
        const p=new URLSearchParams(location.hash.slice(1)),yv=Number(p.get("yaw")),pv=Number(p.get("pitch")),fv=Number(p.get("fov"));
        if(p.has("yaw")&&Number.isFinite(yv))yaw=lonWrap(yv*DEG);
        if(p.has("pitch")&&Number.isFinite(pv))pitch=clamp(pv*DEG,-Math.PI/2+.012,Math.PI/2-.012);
        if(p.has("fov")&&Number.isFinite(fv))fov=clamp(fv*DEG,16*DEG,100*DEG);
      }
      motionReanchor();requestDraw();updateWanted();status();
    }catch(e){console.error(e);$("loading").hidden=true;$("error").hidden=false;}
  }
  function returnPanorama(){
    if(localURL){URL.revokeObjectURL(localURL);localURL=null;}
    if(location.hash)history.replaceState(null,"",location.pathname+location.search);
    if(source!==panorama)showSource(panorama);
    else resetView();
  }
  // Input: mouse, trackpad, touch, keyboard.
  const pointers=new Map();let lastDistance=0,tapCandidate=null;
  // The phone's rear-facing normal determines where to look. Using Z-X'-Y''
  // rather than raw Euler deltas also works when the phone is held sideways.
  function motionDirection(e){
    if(![e.alpha,e.beta,e.gamma].every(Number.isFinite))return null;
    const a=e.alpha*DEG,b=e.beta*DEG,g=e.gamma*DEG;
    const x=-Math.cos(a)*Math.sin(g)-Math.sin(a)*Math.sin(b)*Math.cos(g);
    const y=-Math.sin(a)*Math.sin(g)+Math.cos(a)*Math.sin(b)*Math.cos(g);
    const z=-Math.cos(b)*Math.cos(g),h=Math.hypot(x,y);
    return {yaw:h>.035?Math.atan2(x,y):null,pitch:Math.atan2(z,h)};
  }
  function motionReanchor(){
    if(motionEnabled&&motionReading)motionAnchor={sensorYaw:motionReading.yaw,sensorPitch:motionReading.pitch,yaw,pitch};
  }
  function motionEvent(e){
    if(!motionEnabled||document.hidden)return;
    const r=motionDirection(e);if(!r)return;
    const first=!motionReading;
    if(r.yaw===null&&motionReading)r.yaw=motionReading.yaw;
    motionReading=r;
    if(first){
      clearTimeout(motionTimeout);motionReanchor();
      toast("Motion on — move your phone to look around.");
      return;
    }
    if(!motionAnchor||pointers.size){motionReanchor();return;}
    if(motionAnchor.sensorYaw===null&&r.yaw!==null){
      motionAnchor.sensorYaw=r.yaw;motionAnchor.yaw=yaw;
    }
    const nextYaw=r.yaw===null||motionAnchor.sensorYaw===null?yaw:lonWrap(motionAnchor.yaw+lonWrap(r.yaw-motionAnchor.sensorYaw));
    const nextPitch=clamp(motionAnchor.pitch+r.pitch-motionAnchor.sensorPitch,-Math.PI/2+.012,Math.PI/2-.012);
    // Filter tiny sensor jitter; throttle software drawing and detail requests.
    if(Math.abs(lonWrap(nextYaw-yaw))<.0014&&Math.abs(nextPitch-pitch)<.0014)return;
    const now=performance.now();
    if(cpu&&now-lastMotionRender<33)return;
    yaw=nextYaw;pitch=nextPitch;lastMotionRender=now;
    if(cpu)canvas.classList.add("motion-moving");
    clearTimeout(motionSettle);
    motionSettle=pause(()=>{canvas.classList.remove("motion-moving");requestDraw();scheduleTiles();},160);
    requestDraw();
    if(now-lastMotionTile>=125){lastMotionTile=now;clearTimeout(updateTimer);updateWanted();}
    else scheduleTiles();
  }
  function motionButtonState(){
    const button=$("motion"),label=motionEnabled?"Disable phone motion":"Enable phone motion";
    button.setAttribute("aria-pressed",String(motionEnabled));button.setAttribute("aria-busy",String(motionPending));
    button.title=label;button.setAttribute("aria-label",label);
  }
  function stopMotion(message){
    motionEnabled=false;motionReading=null;motionAnchor=null;
    clearTimeout(motionTimeout);clearTimeout(motionSettle);window.removeEventListener("deviceorientation",motionEvent);
    canvas.classList.remove("motion-moving");motionButtonState();requestDraw();scheduleTiles();
    if(message)toast(message);
  }
  async function toggleMotion(){
    if(motionPending)return;
    if(motionEnabled){stopMotion("Motion off — drag to look around.");return;}
    if(!window.isSecureContext){toast("Phone motion requires HTTPS.");return;}
    if(!window.DeviceOrientationEvent){toast("Phone motion is not supported on this device.");return;}
    motionPending=true;motionButtonState();dismissHint();
    try{
      if(typeof window.DeviceOrientationEvent.requestPermission==="function"){
        if(await window.DeviceOrientationEvent.requestPermission()!=="granted"){
          toast("Motion permission was not granted. You can still drag.");return;
        }
      }
      motionEnabled=true;motionReading=null;motionAnchor=null;lastMotionRender=0;lastMotionTile=0;
      window.addEventListener("deviceorientation",motionEvent);
      toast("Waiting for phone motion…");
      motionTimeout=pause(()=>{if(motionEnabled&&!motionReading)stopMotion("No motion data. Try Safari or Chrome on your phone.");},4500);
    }catch(e){stopMotion("Phone motion is unavailable. You can still drag.");}
    finally{motionPending=false;motionButtonState();}
  }
  $("motion").hidden=!(window.DeviceOrientationEvent&&(navigator.maxTouchPoints>0||matchMedia("(pointer:coarse)").matches));
  $("motion").addEventListener("click",toggleMotion);
  // Resume without jumping if the sensor reference changes in the background.
  document.addEventListener("visibilitychange",()=>{
    if(!document.hidden&&motionEnabled){motionReading=null;motionAnchor=null;clearTimeout(motionTimeout);motionTimeout=pause(()=>{if(motionEnabled&&!motionReading)stopMotion("No motion data. You can still drag.");},4500);}
  });
  function distance(){const p=[...pointers.values()];return p.length>1?Math.hypot(p[0].x-p[1].x,p[0].y-p[1].y):0;}
  canvas.addEventListener("pointerdown",e=>{
    if(e.pointerType==="mouse"&&e.button!==0)return;
    e.preventDefault();canvas.focus({preventScroll:true});
    tapCandidate=pointers.size===0?{id:e.pointerId,x:e.clientX,y:e.clientY,time:performance.now()}:null;
    pointers.set(e.pointerId,{x:e.clientX,y:e.clientY});
    try{canvas.setPointerCapture(e.pointerId);}catch{}
    lastDistance=distance();canvas.classList.add("dragging");dismissHint();
  });
  canvas.addEventListener("pointermove",e=>{
    if(!pointers.has(e.pointerId))return;
    if(tapCandidate&&Math.hypot(e.clientX-tapCandidate.x,e.clientY-tapCandidate.y)>9)tapCandidate=null;
    const old=pointers.get(e.pointerId);pointers.set(e.pointerId,{x:e.clientX,y:e.clientY});
    if(pointers.size===1){const s=fov/Math.max(200,canvas.clientHeight);changeView(-(e.clientX-old.x)*s,(e.clientY-old.y)*s);}
    else{const d=distance();if(lastDistance&&d>0)zoom(lastDistance/d);lastDistance=d;}
  });
  function endPointer(e){
    if(!pointers.has(e.pointerId))return;
    const tap=e.type==="pointerup"&&pointers.size===1&&tapCandidate&&tapCandidate.id===e.pointerId&&
      Math.hypot(e.clientX-tapCandidate.x,e.clientY-tapCandidate.y)<=9&&performance.now()-tapCandidate.time<550;
    tapCandidate=null;pointers.delete(e.pointerId);lastDistance=distance();
    if(!pointers.size){canvas.classList.remove("dragging");motionReanchor();requestDraw();}
    if(tap&&imageOnlyActive())exitImageOnly();
  }
  canvas.addEventListener("pointerup",endPointer);canvas.addEventListener("pointercancel",endPointer);canvas.addEventListener("lostpointercapture",endPointer);
  canvas.addEventListener("wheel",e=>{e.preventDefault();zoom(Math.exp(e.deltaY*(e.deltaMode===1?.03:.0015)));},{passive:false});
  canvas.addEventListener("dblclick",()=>zoom(.75));
  canvas.addEventListener("keydown",e=>{
    if(["ArrowLeft","ArrowRight","ArrowUp","ArrowDown","+","=","-","0","Home"].includes(e.key))e.preventDefault();
    if(e.key==="ArrowLeft")changeView(-fov*.15,0);
    if(e.key==="ArrowRight")changeView(fov*.15,0);
    if(e.key==="ArrowUp")changeView(0,fov*.15);
    if(e.key==="ArrowDown")changeView(0,-fov*.15);
    if(e.key==="+"||e.key==="=")zoom(.82);
    if(e.key==="-")zoom(1.22);
    if(e.key==="0"||e.key==="Home")resetView();
    dismissHint();
  });
  $("zoomIn").addEventListener("click",()=>zoom(.8));$("zoomOut").addEventListener("click",()=>zoom(1.25));
  $("reset").addEventListener("click",()=>{resetView();dismissHint();});
  $("dismissHint").addEventListener("click",dismissHint);
  $("detail").addEventListener("click",()=>{forceHigh=!forceHigh;$("detail").setAttribute("aria-pressed",String(forceHigh));updateWanted();toast(forceHigh?"Maximum detail prioritized":"Adaptive detail enabled");});
  function nativeFullscreen(){return document.fullscreenElement===shell;}
  function imageOnlyActive(){return nativeFullscreen()||immersive;}
  function fullscreenState(){
    const active=imageOnlyActive();
    shell.classList.toggle("image-only",active);
    document.body.classList.toggle("immersive",immersive);
    $("fullscreen").setAttribute("aria-label",active?"Exit fullscreen":"Fullscreen — tap image or press Escape to exit");
    $("fullscreen").title=active?"Exit fullscreen":"Fullscreen — tap image or press Escape to exit";
    $("fullscreenIcon").innerHTML=active?'<path d="M9 4v5H4m11-5v5h5M4 15h5v5m11-5h-5v5"/>':'<path d="M4 9V4h5m6 0h5v5m0 6v5h-5M9 20H4v-5"/>';
    canvas.setAttribute("aria-label",active?"Image-only panorama. Drag to rotate, pinch or scroll to zoom. Tap or press Escape to exit.":"Spherical panorama. Drag to rotate and scroll or pinch to zoom. Use arrow keys to rotate.");
    rectResize();
  }
  async function exitImageOnly(){
    if(immersive){immersive=false;fullscreenState();}
    if(nativeFullscreen()){
      try{await document.exitFullscreen();}catch(e){return;}
    }
    fullscreenState();
  }
  $("fullscreen").addEventListener("click",async()=>{
    if(imageOnlyActive()){await exitImageOnly();return;}
    if(!baseReady){toast("Wait for the panorama to finish loading.");return;}
    dismissHint();$("toast").hidden=true;
    if(dialog.open)dialog.close();
    // iPhone browsers may not support element fullscreen. Hide the viewer UI
    // there too, while leaving the browser's own controls to the browser.
    try{
      if(shell.requestFullscreen&&document.fullscreenEnabled!==false){
        await shell.requestFullscreen();
        if(nativeFullscreen()){fullscreenState();canvas.focus({preventScroll:true});return;}
      }
    }catch{}
    immersive=true;fullscreenState();canvas.focus({preventScroll:true});
  });
  document.addEventListener("fullscreenchange",fullscreenState);
  document.addEventListener("keydown",e=>{
    if(e.key==="Escape"&&imageOnlyActive())exitImageOnly();
  });
  $("home").addEventListener("click",e=>{e.preventDefault();returnPanorama();});
  $("open").addEventListener("click",()=>$("fileInput").click());
  $("fileInput").addEventListener("change",async e=>{
    const file=e.target.files?.[0];e.target.value="";if(!file)return;
    if(!file.type.startsWith("image/")){toast("Choose a JPEG, PNG, or WebP image.");return;}
    const url=URL.createObjectURL(file);
    try{
      const im=await image(url),ratio=im.naturalWidth/im.naturalHeight;
      if(Math.abs(ratio-2)>.06){URL.revokeObjectURL(url);toast("Choose a full 2:1 equirectangular panorama (360° × 180°).");return;}
      if(localURL)URL.revokeObjectURL(localURL);localURL=url;
      showSource({title:file.name.replace(/\.[^.]+$/,""),meta:"Opened locally · Only on this device",width:im.naturalWidth,height:im.naturalHeight,download:url,filename:file.name,img:im,local:true});
    }catch{URL.revokeObjectURL(url);toast("This image could not be opened.");}
  });
  function shareURL(){
    const u=new URL(location.href);u.hash=new URLSearchParams({yaw:(yaw/DEG).toFixed(1),pitch:(pitch/DEG).toFixed(1),fov:(fov/DEG).toFixed(1)}).toString();return u.href;
  }
  const dialog=$("shareDialog");
  $("share").addEventListener("click",()=>{
    if(source.local)return;
    $("shareUrl").value=shareURL();$("nativeShare").hidden=!navigator.share;
    if(dialog.showModal)dialog.showModal();else{copyLink();}
  });
  $("closeShare").addEventListener("click",()=>dialog.close());
  async function copyLink(){
    try{await navigator.clipboard.writeText($("shareUrl").value);}catch{
      $("shareUrl").focus();$("shareUrl").select();if(!document.execCommand("copy")){toast("Select and copy the link manually.");return;}
    }
    toast("Viewer link copied");if(dialog.open)dialog.close();
  }
  $("copyLink").addEventListener("click",copyLink);
  $("nativeShare").addEventListener("click",async()=>{
    try{await navigator.share({title:source.title+" — 360°",text:"Look around this 360° photograph.",url:$("shareUrl").value});dialog.close();}catch(e){if(e.name!=="AbortError")toast("Use Copy link to share this photo.");}
  });
  canvas.addEventListener("webglcontextlost",e=>{e.preventDefault();baseReady=false;$("loading").hidden=false;toast("Recovering graphics…");});
  canvas.addEventListener("webglcontextrestored",()=>{try{initGL();rectResize();showSource(source);}catch{$("loading").hidden=true;$("error").hidden=false;}});
  try{
    try{initGL();}catch(e){console.warn("Using software panorama renderer:",e.message);initCPU();}new ResizeObserver(rectResize).observe(canvas);window.addEventListener("orientationchange",rectResize);rectResize();showSource(panorama,true);
  }catch(e){console.error(e);$("loading").hidden=true;$("error").hidden=false;}
})();
