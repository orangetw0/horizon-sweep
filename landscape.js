/* Horizon Sweep shared code: horizon file parsing, landscape drawing, Stellarium package building. */
(function(){
'use strict';
function mod(a,n){return ((a%n)+n)%n;}
function parseHrz(txt){
  var pts=[], lines=String(txt).split(/\r?\n|\r/);
  for(var i=0;i<lines.length;i++){
    var ln=lines[i].trim(); if(!ln||/^[#;\/]/.test(ln)) continue;
    var tok=ln.split(/[\s;]+/); if(tok.length<2) tok=ln.split(',');
    if(tok.length<2) continue;
    var az=parseFloat(tok[0].replace(',','.')), al=parseFloat(tok[1].replace(',','.'));
    if(isNaN(az)||isNaN(al)||al<-90||al>90||az<-360||az>720) continue;
    pts.push([az>=360&&az%360===0&&pts.length?359.999:mod(az,360),al]);
  }
  pts.sort(function(a,b){return a[0]-b[0];});
  return pts;
}
/*LS-BEGIN*/
function rng(seed){return function(){seed|=0;seed=seed+0x6D2B79F5|0;var t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296;};}
// Horizon exactly as a program reading the file sees it: the file's points joined by straight lines.
function profileFromPoints(pts){
  var n=pts.length; if(!n) return null;
  var N=3600, a=new Float64Array(N), hi=0;
  for(var i=0;i<N;i++){
    var d=i*360/N; while(hi<n&&pts[hi][0]<d) hi++;
    var b=pts[hi%n], p=pts[(hi-1+n)%n], span=mod(b[0]-p[0],360), t=span>1e-9?mod(d-p[0],360)/span:0;
    a[i]=n===1?p[1]:p[1]+(b[1]-p[1])*Math.min(1,t);
  }
  var f=function(az){ var x=mod(az,360)*N/360, i=Math.floor(x), t=x-i; i%=N; return a[i]+(a[(i+1)%N]-a[i])*t; };
  f.max=-90; f.min=90; for(i=0;i<N;i++){ if(a[i]>f.max) f.max=a[i]; if(a[i]<f.min) f.min=a[i]; }
  return f;
}
// Draws a spruce forest whose treetops touch the measured horizon. Trees are built bough by bough from soft, rotated
// strokes: dark needles underneath, snow (or lit needles) on top. Nothing is drawn above the line.
// o: leftAz (azimuth at x=0), altTop, altBot (altitudes at top and bottom rows), style ('snow' or 'summer'), seed, gap,
//    treeline, flat (true for a flat chart such as the preview: shapes are not widened with altitude as the sky panorama needs)
function drawLandscape(ctx,W,H,prof,o){
  var r=rng(o.seed||1), px=W/360, py=H/(o.altTop-o.altBot), TAU=Math.PI*2, i, u;
  var snow=o.style!=='summer';
  function Y(al){return (o.altTop-al)*py;}
  function hU(u){return prof(u+o.leftAz);}
  function yLine(x){return Y(hU(x/px));}
  function stretch(al){return o.flat?1:1/Math.cos(Math.min(72,Math.max(0,al))*Math.PI/180);}
  function sprite(rgb){ // one soft stroke: solid core fading to nothing
    var c=document.createElement('canvas'); c.width=c.height=64; var g=c.getContext('2d');
    var gr=g.createRadialGradient(32,32,0,32,32,32);
    gr.addColorStop(0,'rgba('+rgb+',1)'); gr.addColorStop(0.6,'rgba('+rgb+',1)'); gr.addColorStop(0.84,'rgba('+rgb+',0.55)'); gr.addColorStop(1,'rgba('+rgb+',0)');
    g.fillStyle=gr; g.fillRect(0,0,64,64); return c;
  }
  // three depths: 0 far and hazy, 1 middle, 2 near and crisp. d dark needles, m mid needles, l snow or lit tops, la its strength
  var PAL=(snow?[['58,64,69','68,74,79','104,110,117',0.5],['40,46,48','54,61,62','132,138,145',0.7],['25,30,31','43,50,50','168,173,180',0.85]]
               :[['30,43,40','38,53,48','58,78,68',0.4],['21,34,28','31,47,38','60,88,68',0.5],['14,24,19','26,41,31','70,100,76',0.55]])
    .map(function(p){return {d:sprite(p[0]),m:sprite(p[1]),l:sprite(p[2]),la:p[3]};});
  var S_MASS=sprite(snow?'30,35,37':'15,23,19'), S_GHI=sprite(snow?'178,183,190':'30,40,28'), S_GSH=sprite(snow?'92,97,106':'9,12,9'),
      S_RHI=sprite(snow?'192,197,203':'98,106,110'), S_RSH=sprite(snow?'84,90,99':'20,24,28');
  var minR=Math.max(0.7,py*0.05);
  // mode 0: tree stroke, dropped if it would cross the line (a bough cut short). mode 1: shading, slid down under the line.
  function stamp(sp,x,y,rx,ry,rot,a,mode){
    if(rx<minR) rx=minR; if(ry<minR) ry=minR;
    var cs=Math.cos(rot), sn=Math.sin(rot), ex=Math.abs(cs)*rx+Math.abs(sn)*ry, ey=Math.abs(sn)*rx+Math.abs(cs)*ry;
    var lim=Math.max(yLine(x-ex*0.8),yLine(x),yLine(x+ex*0.8))+ey*0.88;
    if(y<lim){ if(!mode&&lim-y>ey*0.5) return; y=lim; }
    ctx.globalAlpha=a;
    for(var w=-1;w<=1;w++){
      if(w===-1&&x+ex<=W) continue; if(w===1&&x-ex>=0) continue;
      ctx.setTransform(cs,sn,-sn,cs,x+w*W,y); ctx.drawImage(sp,-rx,-ry,2*rx,2*ry);
    }
  }
  var n=Math.min(Math.max(W,720),2880);
  function under(drop){
    ctx.beginPath(); ctx.moveTo(-4,H+4); ctx.lineTo(-4,Y(hU(0)-drop(0)));
    for(i=0;i<=n;i++){u=i/n*360; ctx.lineTo(u*px,Y(hU(u)-drop(u)));}
    ctx.lineTo(W+4,Y(hU(0)-drop(0))); ctx.lineTo(W+4,H+4); ctx.closePath();
  }
  function zero(){return 0;}
  var G0=o.gap==null?0.5:Math.max(0,Math.min(1,o.gap));   // 0 = flat edge on the line, 1 = deepest gaps between treetops
  // Bare ground is only believable on gentle, hill-like stretches: anything steep or very high is treated as tall nearby trees.
  var TL=o.treeline==null?1:o.treeline, lo=Math.max(0,prof.min), hi=Math.min(prof.max,40), bare=TL<1&&hi-lo>1, T0=lo+(hi-lo)*TL;
  var q1=r()*TAU,q2=r()*TAU,q3=r()*TAU, tAmp=Math.min(2,(hi-lo)*0.08), hill=new Float32Array(360), j0, k0;
  function sstep(a,b,x){ var t=Math.max(0,Math.min(1,(x-a)/(b-a))); return t*t*(3-2*t); }
  if(bare){
    var raw=new Float32Array(360);
    for(j0=0;j0<360;j0++){ var smax=0; for(k0=-6;k0<=6;k0++){ var sl0=Math.abs(hU(j0+k0+1)-hU(j0+k0-1))/2; if(sl0>smax) smax=sl0; }
      raw[j0]=(1-sstep(0.5,0.9,smax))*(1-sstep(32,42,hU(j0))); }
    for(j0=0;j0<360;j0++){ var acc0=0; for(k0=-4;k0<=4;k0++) acc0+=raw[(j0+k0+360)%360]; hill[j0]=acc0/9; }
  }
  function hillAt(u){ var x=((u%360)+360)%360, i0=Math.floor(x), t=x-i0; return hill[i0]+(hill[(i0+1)%360]-hill[i0])*t; }
  function treeTop(u){ if(!bare) return 1e9; var a=u*Math.PI/180; return T0+tAmp*(Math.sin(3*a+q1)+0.6*Math.sin(11*a+q2)+0.4*Math.sin(29*a+q3))+(1-hillAt(u))*200; }
  function cU(u){ return Math.min(hU(u),treeTop(u)); }   // top of the canopy at each azimuth
  function Gf(u){ return cU(u)<hU(u)-0.05?Math.max(G0,0.5):G0; }
  var p1=r()*TAU,p2=r()*TAU,p3=r()*TAU;
  function relief(u){ var h=Math.max(cU(u),2), a=u*Math.PI/180;
    return Math.min(9,Math.max(1,h*0.16))*(0.85+0.12*Math.sin(5*a+p1)+0.08*Math.sin(17*a+p2)+0.06*Math.sin(41*a+p3)); }
  function fillDrop(u){return relief(u)*2.6*Gf(u);}
  // Near steep steps the dark backing is pulled back sideways, so the step is edged by boughs instead of a straight wall.
  var EN=1440, ero=null;
  if(G0>0){ ero=new Float32Array(EN);
    for(var e0=0;e0<EN;e0++){ var ue=e0*360/EN, ce=cU(ue), ew=Math.min(8,G0*2*Math.min(4,relief(ue)*0.45)*stretch(ce)), mn=ce;
      for(var v0=0.25;v0<=ew;v0+=0.25){ var c1=cU(ue+v0), c2=cU(ue-v0); if(c1<mn) mn=c1; if(c2<mn) mn=c2; }
      ero[e0]=mn; } }
  function eU(u){ var x=((u%360)+360)%360*EN/360, i0=Math.floor(x), t=x-i0; i0%=EN; return ero[i0]+(ero[(i0+1)%EN]-ero[i0])*t; }
  function forestTop(u){ return Math.min(ero?eU(u):1e9,cU(u)-fillDrop(u)); }
  function forestDrop(u){return hU(u)-forestTop(u);}
  var g1=r()*TAU,g2=r()*TAU;
  function groundTop(u){ var a=u*Math.PI/180; return 1.2+1.0*Math.sin(3*a+g1)+0.6*Math.sin(8*a+g2); }

  ctx.save(); under(zero); ctx.clip();   // safety net only; strokes already stay below the line

  // 1. bare hillside behind the trees, where the horizon is gentle enough to be one
  var span=o.altTop-o.altBot, g;
  function grad(stops){ g=ctx.createLinearGradient(0,Y(o.altTop),0,Y(o.altBot)); stops.forEach(function(s){ g.addColorStop(Math.min(1,Math.max(0,(o.altTop-s[0])/span)),s[1]); }); return g; }
  if(bare){
    under(function(u){ var dd=treeTop(u)-hU(u); return dd>0?dd*8:0; });
    ctx.fillStyle=grad(snow?[[hi,'rgb(156,161,169)'],[Math.max(lo,T0-6),'rgb(116,121,130)']]:[[hi,'rgb(58,66,72)'],[Math.max(lo,T0-6),'rgb(30,38,40)']]); ctx.fill();
    for(u=0;u<360;u+=0.7){
      var hh=hU(u), tt=treeTop(u); if(hh<tt+0.3) continue;
      var sl=hU(u+1.2)-hU(u-1.2), lit=sl>0, am=Math.min(0.3,0.05+Math.abs(sl)*0.09), dir=sl>0?-1:1, ss=stretch(hh);
      for(var kk=0;kk<9;kk++){ var al0=hh-0.5-kk*(1+0.5*r()); if(al0<tt-1.5) break;
        stamp(lit?S_RHI:S_RSH,(u+dir*kk*(0.5+0.5*r()))*px,Y(al0),(1+0.8*r())*px*ss,(0.7+0.5*r())*py,0,am/(1+0.35*kk),1); }
    }
  }
  // 2. the dark interior of the forest, set below the line so treetops stand clear of it
  var top=Math.max(prof.max,5);
  ctx.setTransform(1,0,0,1,0,0); ctx.globalAlpha=1;
  under(forestDrop); ctx.fillStyle=grad(snow?[[top,'rgb(34,39,41)'],[0,'rgb(22,26,27)']]:[[top,'rgb(18,27,22)'],[0,'rgb(11,16,13)']]); ctx.fill();
  for(u=0;u<360;u+=0.35){ var hb=forestTop(u), sb=stretch(hb); stamp(S_MASS,u*px,Y(hb)+py*0.15,0.55*px*sb,0.5*py,0,1,1); }
  // 3. the ground: snow (or dark turf) from the nadir up to a gently rolling edge
  ctx.setTransform(1,0,0,1,0,0); ctx.globalAlpha=1;
  ctx.beginPath(); ctx.moveTo(-4,H+4);
  for(i=0;i<=720;i++){ u=i/2; ctx.lineTo(u*px,Y(Math.min(groundTop(u),hU(u)))); }
  ctx.lineTo(W+4,H+4); ctx.closePath();
  ctx.fillStyle=grad(snow?[[3,'rgb(140,146,155)'],[-6,'rgb(152,158,166)'],[-35,'rgb(122,127,136)'],[-90,'rgb(88,92,100)']]:[[3,'rgb(20,27,18)'],[-30,'rgb(15,20,13)'],[-90,'rgb(9,11,8)']]); ctx.fill();
  for(i=0;i<260;i++){ var ug=r()*360, ag=groundTop(ug)-1.5-Math.pow(r(),1.6)*70, sz=2+7*r();
    stamp(r()<0.5?S_GHI:S_GSH,ug*px,Y(ag),sz*px*(1+Math.abs(ag)/40),sz*py*0.16,(r()-0.5)*0.25,0.06+0.1*r(),1); }

  // 4. trees
  function spruce(u0,tip,base,hw,lv,spanD){
    var P=PAL[lv], Ht=Math.max(1,tip-base), bottom=Math.max(base,tip-spanD), step=(lv===2?1.0:lv===1?1.4:1.9)*Math.max(1,Ht/34);
    var lean=(r()-0.5)*0.05, nb=lv===0?2:3, nlev=Math.max(1,Math.floor((tip-bottom)/step)), j, side, k2;
    for(j=nlev;j>=0;j--){   // lowest whorl first, so each higher bough lies over the one below
      var a=tip-(j+0.2+0.4*r())*step, t=Math.max(0,(tip-a)/Ht), half=hw*(0.03+0.97*Math.pow(t,0.8)), st=stretch(a), xc=(u0+lean*(tip-a)*st)*px, y=Y(a);
      stamp(P.d,xc,y,Math.max(half*0.45*st*px,minR),step*py*1.1,0,1,0);
      for(side=-1;side<=1;side+=2){
        if(j>2&&r()<0.12) continue;
        // a bough leaves the trunk nearly level and droops more toward its tip
        var len=half*(0.5+0.8*r()), droop=0.18+0.35*t+0.3*r(), dx=len*st*px, dy=len*droop*py, seg=Math.sqrt(dx*dx+dy*dy)/nb;
        for(k2=0;k2<nb;k2++){ var f=(k2+0.55)/nb, bx=xc+side*dx*f, by=y+dy*f*f*1.25, rot=side*Math.atan2(2.5*dy*f,dx), th=step*py*(0.95-0.4*f);
          stamp(r()<0.35?P.m:P.d,bx,by,seg*0.95,th,rot,1,0);
          // snow lies in short clumps on top of the bough, heavier toward the outside
          if(r()<0.3+0.4*f) stamp(P.l,bx+side*seg*(r()-0.3)*0.5,by-th*0.45,seg*(0.45+0.45*r()),th*(0.2+0.16*r()),rot,P.la*(0.45+0.55*r()),0); }
      }
    }
  }
  // azimuth spacing at which neighbouring crowns meet about tg degrees below their tips
  function spacing(u,hw,Hv){ var tg=relief(u)*(0.45+1.3*G0), t=Math.min(1,tg/Hv); return 2*hw*(0.03+0.97*Math.pow(t,0.8)); }
  function skyline(lv,drop){
    u=r()*2;
    while(u<360){ var c=cU(u), Hv=Math.max(3,c+2), hw=Hv*(0.12+0.1*r());
      spruce(u,c-relief(u)*G0*drop*r(),-2,hw,lv,Math.max(12,relief(u)*4.5));
      u+=Math.max(0.5,spacing(u,hw,Hv)*stretch(c)*(0.75+0.5*r())); }
  }
  skyline(0,1.2); skyline(1,0.5);
  for(var k=0;k<3;k++){            // lower trees inside the forest, for depth
    u=r()*5;
    while(u<360){ var cm=cU(u), tipM=cm*(0.3+0.5*r()); if(tipM>groundTop(u)+4) spruce(u,tipM,-2,(tipM+2)*(0.15+0.05*r()),1,16); u+=7+8*r(); }
  }
  u=r()*6;                         // near trees, drawn whole from the ground to the line
  while(u<360){ var cn=cU(u);
    if(cn>6){ var bs=-3+4*r(), tn=cn-0.1-relief(u)*G0*0.3*r(); spruce(u,tn,bs,(tn-bs)*(0.15+0.05*r()),2,999); }
    u+=9+9*r(); }
  for(i=0;i<34;i++){               // young trees at the forest edge and out on the open ground
    var us=r()*360, cs2=cU(us), far=i<22, ts=far?2+9*r():-4-16*r(), hs=far?3+5*r():4+6*r();
    if(far&&ts>cs2-3) continue;
    spruce(us,ts,ts-hs,hs*0.22,2,999); }
  ctx.setTransform(1,0,0,1,0,0); ctx.globalAlpha=1; ctx.restore();
}
/*LS-END*/
var CRCT=null;
function crc32(b){ if(!CRCT){CRCT=new Uint32Array(256);for(var n=0;n<256;n++){var c=n;for(var k=0;k<8;k++)c=c&1?0xEDB88320^(c>>>1):c>>>1;CRCT[n]=c>>>0;}}
  var crc=-1; for(var i=0;i<b.length;i++) crc=CRCT[(crc^b[i])&255]^(crc>>>8); return (crc^-1)>>>0; }
function strBytes(s){ if(window.TextEncoder) return new TextEncoder().encode(s); var a=new Uint8Array(s.length); for(var i=0;i<s.length;i++)a[i]=s.charCodeAt(i)&255; return a; }
function zipStore(files){ // uncompressed zip; the PNG is already compressed
  var parts=[], cen=[], off=0, d=new Date();
  var dt=((d.getFullYear()-1980)<<9)|((d.getMonth()+1)<<5)|d.getDate(), tm=(d.getHours()<<11)|(d.getMinutes()<<5)|(d.getSeconds()>>1);
  files.forEach(function(f){
    var nm=strBytes(f.name), crc=crc32(f.data), sz=f.data.length;
    var h=new DataView(new ArrayBuffer(30)); h.setUint32(0,0x04034b50,true); h.setUint16(4,20,true); h.setUint16(6,0,true); h.setUint16(8,0,true);
    h.setUint16(10,tm,true); h.setUint16(12,dt,true); h.setUint32(14,crc,true); h.setUint32(18,sz,true); h.setUint32(22,sz,true); h.setUint16(26,nm.length,true); h.setUint16(28,0,true);
    parts.push(h.buffer,nm,f.data);
    var c=new DataView(new ArrayBuffer(46)); c.setUint32(0,0x02014b50,true); c.setUint16(4,20,true); c.setUint16(6,20,true); c.setUint16(8,0,true); c.setUint16(10,0,true);
    c.setUint16(12,tm,true); c.setUint16(14,dt,true); c.setUint32(16,crc,true); c.setUint32(20,sz,true); c.setUint32(24,sz,true); c.setUint16(28,nm.length,true);
    c.setUint16(30,0,true); c.setUint16(32,0,true); c.setUint16(34,0,true); c.setUint16(36,0,true); c.setUint32(38,0,true); c.setUint32(42,off,true);
    cen.push(c.buffer,nm); off+=30+nm.length+sz;
  });
  var csz=0; cen.forEach(function(x){csz+=x.byteLength;});
  var e=new DataView(new ArrayBuffer(22)); e.setUint32(0,0x06054b50,true); e.setUint16(8,files.length,true); e.setUint16(10,files.length,true); e.setUint32(12,csz,true); e.setUint32(16,off,true);
  return new Blob(parts.concat(cen,[e.buffer]),{type:'application/zip'});
}

function slug(name){ return (String(name||'').trim().replace(/[^A-Za-z0-9]+/g,'_').replace(/^_+|_+$/g,'')||'horizon').slice(0,40); }
function landscapeIni(name,showLine,minB){
  var nm=String(name||'').replace(/[\r\n]/g,' ').trim()||'My Horizon';
  return ['[landscape]','name = '+nm,'author = Horizon Sweep','description = Measured horizon with a generated spruce forest. Azimuths are from true north.',
    'type = spherical','maptex = horizon.png','angle_rotatez = 0','polygonal_horizon_list = horizon.txt','polygonal_horizon_list_mode = azDeg_altDeg','polygonal_angle_rotatez = 0']
    .concat(['minimal_brightness = '+(minB==null?0.25:Math.max(0,Math.min(1,minB))).toFixed(2)],showLine?['horizon_line_color = 1.0,0.6,0.0']:[]).join('\r\n')+'\r\n';
}
function num(v,d){ return String(+v.toFixed(d)); }
// o: text, name, line, size, style, seed, gap, treeline. done(result) or done(null, message).
function buildPackage(o,done){
  var pts=parseHrz(o.text), prof=profileFromPoints(pts);
  if(!prof){ done(null,'No azimuth and altitude pairs to draw'); return; }
  var W=o.size, H=W/2, t0=performance.now(), cv=document.createElement('canvas'); cv.width=W; cv.height=H;
  var ctx=cv.getContext('2d');
  if(!ctx||cv.width!==W){ done(null,'This device could not make an image that large. Try a smaller size.'); return; }
  try{ drawLandscape(ctx,W,H,prof,{leftAz:90,altTop:90,altBot:-90,style:o.style,seed:o.seed,gap:o.gap,treeline:o.treeline}); }
  catch(e){ done(null,'Drawing failed. Try a smaller size.'); return; }
  var drawMs=Math.round(performance.now()-t0);
  cv.toBlob(function(png){
    cv.width=cv.height=0;
    if(!png){ done(null,'Could not encode the image. Try a smaller size.'); return; }
    var fr=new FileReader();
    fr.onload=function(){
      var txt=pts.map(function(p){return num(p[0],3)+' '+num(p[1],2);}).join('\r\n')+'\r\n';
      var zip=zipStore([{name:'landscape.ini',data:strBytes(landscapeIni(o.name,o.line,o.minBright))},{name:'horizon.png',data:new Uint8Array(fr.result)},{name:'horizon.txt',data:strBytes(txt)}]);
      done({png:png,zip:zip,drawMs:drawMs,totalMs:Math.round(performance.now()-t0)});
    };
    fr.onerror=function(){ done(null,'Could not read the image back'); };
    fr.readAsArrayBuffer(png);
  },'image/png');
}
// Draws the landscape over a starry sky, north at the left edge, and measures the sky showing under the line.
function drawPreview(c,prof,o){
  var rect=c.getBoundingClientRect(), k=Math.min(window.devicePixelRatio||1,3), w=Math.round(rect.width*k), h=Math.round(rect.height*k);
  if(!w||!h) return null;
  c.width=w; c.height=h; var ctx=c.getContext('2d');
  var sky=ctx.createLinearGradient(0,0,0,h); sky.addColorStop(0,'#0a1230'); sky.addColorStop(1,'#243a63'); ctx.fillStyle=sky; ctx.fillRect(0,0,w,h);
  var sr=rng(5); ctx.fillStyle='#fff'; for(var i=0;i<w*h/2500;i++){ ctx.globalAlpha=0.3+0.7*sr(); ctx.fillRect(sr()*w,sr()*h,k,k); } ctx.globalAlpha=1;
  if(!prof) return null;
  var top=Math.max(25,Math.ceil((prof.max+8)/5)*5), bot=-4;
  var off=document.createElement('canvas'); off.width=w; off.height=h; var octx=off.getContext('2d');
  drawLandscape(octx,w,h,prof,{leftAz:0,altTop:top,altBot:bot,style:o.style,seed:o.seed,gap:o.gap,treeline:o.treeline,flat:true});
  ctx.drawImage(off,0,0);
  ctx.font=(10*k)+'px ui-monospace,Menlo,monospace'; ctx.textBaseline='bottom'; ctx.fillStyle='rgba(255,255,255,.8)';
  [['N',0],['E',90],['S',180],['W',270]].forEach(function(l){ ctx.textAlign=l[1]?'center':'left'; ctx.fillText(l[0],l[1]/360*w+(l[1]?0:3*k),h-2*k); });
  try{
    var d=octx.getImageData(0,0,w,h).data, degPx=(top-bot)/h, sum=0, mx=0, under=0;
    for(var x=0;x<w;x++){ var hz=prof(x/w*360), y0=Math.max(0,Math.ceil((top-hz)/degPx)), y=y0; while(y<h&&d[(y*w+x)*4+3]<128) y++;
      var gp=(y-y0)*degPx; sum+=gp; if(gp>mx) mx=gp; under+=Math.max(0,hz); }
    return {mean:sum/w,max:mx,pct:under>0?Math.min(100,sum/under*100):0};
  }catch(e){ return null; }
}
function gapText(st){
  return st.mean<0.05?'Flat edge: the image is solid right up to the measured line.':
    'Sky showing under the measured line: '+st.mean.toFixed(1)+'° on average, '+st.max.toFixed(1)+'° at the deepest, about '+st.pct.toFixed(0)+'% of the blocked area.';
}
window.HS={parseHrz:parseHrz,rng:rng,profileFromPoints:profileFromPoints,drawLandscape:drawLandscape,zipStore:zipStore,strBytes:strBytes,
  slug:slug,landscapeIni:landscapeIni,buildPackage:buildPackage,drawPreview:drawPreview,gapText:gapText};
})();
