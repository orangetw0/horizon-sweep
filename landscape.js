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
// Draws ground and trees as layers of soft-edged foliage clumps. Every clump is kept below the horizon, so the
// measured line is the envelope the treetops touch and nothing is drawn above it.
// o: leftAz (azimuth at x=0), altTop, altBot (altitudes at top and bottom rows), style, seed, gap, treeline,
//    flat (true for a flat chart such as the preview: shapes are not widened with altitude as the sky panorama needs)
function drawLandscape(ctx,W,H,prof,o){
  var r=rng(o.seed||1), px=W/360, py=H/(o.altTop-o.altBot), TAU=Math.PI*2, i, u;
  function Y(al){return (o.altTop-al)*py;}
  function hU(u){return prof(u+o.leftAz);}
  function yLine(x){return Y(hU(x/px));}
  function stretch(al){return o.flat?1:1/Math.cos(Math.min(72,Math.max(0,al))*Math.PI/180);}
  function sprite(rgb){ // one soft round clump: solid core fading to nothing
    var c=document.createElement('canvas'); c.width=c.height=64; var g=c.getContext('2d');
    var gr=g.createRadialGradient(32,32,0,32,32,32);
    gr.addColorStop(0,'rgba('+rgb+',1)'); gr.addColorStop(0.6,'rgba('+rgb+',1)'); gr.addColorStop(0.84,'rgba('+rgb+',0.55)'); gr.addColorStop(1,'rgba('+rgb+',0)');
    g.fillStyle=gr; g.fillRect(0,0,64,64); return c;
  }
  var S_BASE=sprite('26,40,33'), S_HAZE=sprite('29,42,40'), S_HI=sprite('56,82,68'), S_SH=sprite('10,16,13'), S_RHI=sprite('98,106,110'), S_RSH=sprite('20,24,28'), S_MASS=sprite('19,29,24');
  var TINT=[[S_BASE,S_HI],[sprite('23,37,36'),sprite('50,76,74')],[sprite('30,40,29'),sprite('56,74,56')]];
  var minR=Math.max(0.7,py*0.05);
  function stamp(sp,x,y,rx,ry,a){
    if(rx<minR) rx=minR; if(ry<minR) ry=minR;
    var lim=Math.max(yLine(x-rx*0.8),yLine(x),yLine(x+rx*0.8))+ry*0.9; if(y<lim) y=lim;
    ctx.globalAlpha=a; ctx.drawImage(sp,x-rx,y-ry,2*rx,2*ry);
    if(x-rx<0) ctx.drawImage(sp,x-rx+W,y-ry,2*rx,2*ry);
    if(x+rx>W) ctx.drawImage(sp,x-rx-W,y-ry,2*rx,2*ry);
  }
  var n=Math.min(Math.max(W,720),2880);
  function under(drop){
    ctx.beginPath(); ctx.moveTo(-4,H+4); ctx.lineTo(-4,Y(hU(0)-drop(0)));
    for(i=0;i<=n;i++){u=i/n*360; ctx.lineTo(u*px,Y(hU(u)-drop(u)));}
    ctx.lineTo(W+4,Y(hU(0)-drop(0))); ctx.lineTo(W+4,H+4); ctx.closePath();
  }
  function zero(){return 0;}
  var G0=o.gap==null?0.5:Math.max(0,Math.min(1,o.gap));   // 0 = flat edge on the line, 1 = deepest gaps between treetops
  // Tree line: above it the hills are bare, below it they are wooded. cU is the top of the canopy at each azimuth.
  // Bare ground is only believable on gentle, hill-like stretches: anything steep or very high is treated as tall nearby trees.
  var TL=o.treeline==null?1:o.treeline, lo=Math.max(0,prof.min), hi=Math.min(prof.max,40), bare=TL<1&&hi-lo>1, T0=lo+(hi-lo)*TL;
  var q1=r()*TAU,q2=r()*TAU,q3=r()*TAU, tAmp=Math.min(2,(hi-lo)*0.08), hill=new Float32Array(360), j0, k0;
  function sstep(a,b,x){ var t=Math.max(0,Math.min(1,(x-a)/(b-a))); return t*t*(3-2*t); }
  if(bare){
    var raw=new Float32Array(360);
    for(j0=0;j0<360;j0++){ var smax=0; for(k0=-6;k0<=6;k0++){ var sl0=Math.abs(hU(j0+k0+1)-hU(j0+k0-1))/2; if(sl0>smax) smax=sl0; }
      raw[j0]=(1-sstep(0.5,0.9,smax))*(1-sstep(32,42,hU(j0))); }
    for(j0=0;j0<360;j0++){ var acc=0; for(k0=-4;k0<=4;k0++) acc+=raw[(j0+k0+360)%360]; hill[j0]=acc/9; }
  }
  function hillAt(u){ var x=((u%360)+360)%360, i0=Math.floor(x), t=x-i0; return hill[i0]+(hill[(i0+1)%360]-hill[i0])*t; }
  function treeTop(u){ if(!bare) return 1e9; var a=u*Math.PI/180; return T0+tAmp*(Math.sin(3*a+q1)+0.6*Math.sin(11*a+q2)+0.4*Math.sin(29*a+q3))+(1-hillAt(u))*200; }
  function cU(u){ return Math.min(hU(u),treeTop(u)); }
  function Gf(u){ return cU(u)<hU(u)-0.05?Math.max(G0,0.5):G0; }   // trees standing in front of a bare slope always keep their shape
  function fillDrop(u){return relief(u)*3.2*Gf(u);}
  // Near steep steps the solid mass is pulled back sideways, so the step is edged by lumpy tree crowns instead of a straight wall.
  var EN=1440, ero=null;
  function eU(u){ var x=((u%360)+360)%360*EN/360, i0=Math.floor(x), t=x-i0; i0%=EN; return ero[i0]+(ero[(i0+1)%EN]-ero[i0])*t; }
  function forestTop(u){ return Math.min(ero?eU(u):1e9,cU(u)-fillDrop(u)); }
  function forestDrop(u){return hU(u)-forestTop(u);}
  ctx.save(); under(zero); ctx.clip();   // safety net only; clumps already stay below the line

  // 1. forest mass and ground: one continuous dark gradient, set a little below the line so treetops stand clear of it
  var p1=r()*TAU,p2=r()*TAU,p3=r()*TAU;
  function relief(u){ var h=Math.max(cU(u),2), a=u*Math.PI/180;
    return Math.min(9,Math.max(1,h*0.16))*(0.85+0.12*Math.sin(5*a+p1)+0.08*Math.sin(17*a+p2)+0.06*Math.sin(41*a+p3)); }
  if(G0>0){ ero=new Float32Array(EN);
    for(var e0=0;e0<EN;e0++){ var ue=e0*360/EN, ce=cU(ue), ew=Math.min(8,G0*2*Math.min(4,relief(ue)*0.45)*stretch(ce)), mn=ce;
      for(var v0=0.25;v0<=ew;v0+=0.25){ var c1=cU(ue+v0), c2=cU(ue-v0); if(c1<mn) mn=c1; if(c2<mn) mn=c2; }
      ero[e0]=mn; } }
  var top=Math.max(prof.max,5), span=o.altTop-o.altBot, g=ctx.createLinearGradient(0,Y(o.altTop),0,Y(o.altBot));
  function st(al,c){ g.addColorStop(Math.min(1,Math.max(0,(o.altTop-al)/span)),c); }
  st(top,'rgb(20,31,26)'); st(top*0.4,'rgb(17,26,22)'); st(0,'rgb(14,21,17)'); st(-8,'rgb(16,20,14)'); st(-90,'rgb(9,11,9)');
  if(bare){
    // distant bare hillside: slightly lighter and bluer than the trees, lit softly from the left
    var hg=ctx.createLinearGradient(0,Y(hi),0,Y(Math.max(lo,T0-6)));
    hg.addColorStop(0,'rgb(58,66,72)'); hg.addColorStop(1,'rgb(30,38,40)');
    under(function(u){ var dd=treeTop(u)-hU(u); return dd>0?dd*8:0; }); ctx.fillStyle=hg; ctx.fill();   // only where the hill rises above the tree line
    for(u=0;u<360;u+=0.7){
      var hh=hU(u), tt=treeTop(u); if(hh<tt+0.3) continue;
      var sl=hU(u+1.2)-hU(u-1.2), lit=sl>0, am=Math.min(0.3,0.05+Math.abs(sl)*0.09), dir=sl>0?-1:1, ss=stretch(hh);
      for(var kk=0;kk<9;kk++){ var al0=hh-0.5-kk*(1+0.5*r()); if(al0<tt-1.5) break;
        stamp(lit?S_RHI:S_RSH,(u+dir*kk*(0.5+0.5*r()))*px,Y(al0),(1+0.8*r())*px*ss,(0.7+0.5*r())*py,am/(1+0.35*kk)); }
    }
    ctx.globalAlpha=1;
  }
  under(forestDrop); ctx.fillStyle=g; ctx.fill();
  for(u=0;u<360;u+=0.35){ var hb=forestTop(u), sb=stretch(hb); stamp(S_MASS,u*px,Y(hb)+py*0.15,0.55*px*sb,0.5*py,1); }

  // 2. trees
  function broadleaf(x,ty,hp,hw,sp,shade,hi){ hi=hi||S_HI;
    var ch=hp*0.78, lobes=4+Math.floor(r()*3)+Math.min(7,Math.floor(hp/py/4)), ls=Math.sqrt(5/lobes), L=[], j, q;
    L.push([x+(r()-0.5)*hw*0.3, ty+ch*0.3*ls, hw*0.55*ls, ch*0.3*ls]);
    for(j=1;j<lobes;j++){ var a=r()*TAU, d=(0.3+0.55*r())*(1-0.35*ls); L.push([x+Math.cos(a)*hw*d, ty+ch*(0.55+0.42*Math.sin(a)*d), hw*(0.38+0.2*r())*ls, ch*(0.2+0.1*r())*ls]); }
    for(q=0;q<3;q++) stamp(sp,x+(r()-0.5)*hw*0.3,ty+ch*0.8+hp*0.12*q/2,hw*0.16,hp*0.07,1);   // trunk
    for(j=0;j<lobes;j++){ var l=L[j];
      stamp(sp,l[0],l[1],l[2]*0.7,l[3]*0.7,1);
      for(q=0;q<20;q++){ var a2=r()*TAU, d2=Math.sqrt(r()), s=0.14+0.16*r();
        stamp(sp,l[0]+Math.cos(a2)*d2*l[2]*(1-s*0.5),l[1]+Math.sin(a2)*d2*l[3]*(1-s*0.5),l[2]*s,l[3]*s,1); } }
    if(!shade) return;
    for(j=0;j<lobes;j++){ var m=L[j];
      for(q=0;q<5;q++){ var s2=0.2+0.22*r(); stamp(S_SH,m[0]+m[2]*(0.05+0.5*r()),m[1]+m[3]*(0.1+0.5*r()),m[2]*s2,m[3]*s2,0.28); }
      for(q=0;q<10;q++){ var s3=0.1+0.12*r(); stamp(hi,m[0]-m[2]*(0.05+0.5*r()),m[1]-m[3]*(0.1+0.5*r()),m[2]*s3,m[3]*s3,0.14+0.2*r()); } }
  }
  function conifer(x,ty,hp,hw,sp,shade,hi){ hi=hi||S_HI;
    var Lv=20+Math.floor(r()*9), tiers=6+Math.floor(r()*4), lean=(r()-0.5)*hw*0.25, step=hp/Lv, j;
    for(j=0;j<Lv;j++){
      var t=(j+0.5)/Lv, f=(t*tiers)%1, w=hw*(0.04+0.96*Math.pow(t,0.9))*(0.55+0.45*f), y=ty+t*hp*0.94, cx=x+lean*t;
      stamp(sp,cx,y,w*0.55,step*1.5,1);
      var wl=w*(0.75+0.5*r()), wr=w*(0.75+0.5*r());
      stamp(sp,cx-wl*0.6,y+wl*0.1,wl*0.5,step*1.1+wl*0.07,0.9);
      stamp(sp,cx+wr*0.6,y+wr*0.1,wr*0.5,step*1.1+wr*0.07,0.9);
      if(shade&&j>1){
        stamp(S_SH,cx+wr*0.45,y+step*0.6,wr*0.45,step*1.1,0.35);
        stamp(hi,cx-wl*0.5,y-step*0.15,wl*0.42,step*0.7,(f>0.4?0.2:0.1)+0.18*r());
      }
    }
    stamp(sp,x+lean,ty+hp*0.97,hw*0.07,hp*0.05,1);
  }
  function row(back){
    u=r()*2;
    while(u<360){
      var h=cU(u), G=Gf(u), Gs=Math.max(G,0.4), Hd=relief(u)*(1.5+1.4*r())*(0.7+0.6*Gs);
      var con=o.style==='conifer'?true:(o.style==='broadleaf'?false:r()<0.55);
      var wd=Hd*(con?0.3+0.1*r():0.62+0.28*r());
      var tip=back?h-Hd*(0.12+0.25*r())*2*G:h-(r()<0.3?Hd*0.1*r():0);
      var wAz=wd*stretch(tip), x=u*px;
      var edge=Math.min(cU(u-wAz*0.5),cU(u+wAz*0.5))<h-Hd*0.6;   // a steep step under this tree: left to the flank trees below
      var tn=TINT[Math.floor(r()*3)];
      if(!edge) (con?conifer:broadleaf)(x,Y(tip),Hd*py,wAz*px/2,back?S_HAZE:tn[0],!back,tn[1]);
      u+=wAz*(back?0.4+0.35*r():0.36+0.34*r())*(0.75+0.5*Gs);
    }
  }
  row(true); row(false);
  // Steep steps read as the side of tall trees: conifers stacked up the step, each with the foot of its outer boughs on the
  // measured line and its tip set back inside, so the edge is a run of tree flanks rather than a wall.
  var fdu=0.2, acc=0, fu;
  for(fu=0;fu<360;fu+=fdu){
    var ca=cU(fu), cb=cU(fu+fdu), rise=cb-ca;
    if(Math.abs(rise)*py<2.2*fdu*px){ acc=0; continue; }
    acc+=Math.abs(rise);
    var dirF=rise>0?1:-1, ub=fu+fdu*0.5, ab=(ca+cb)/2, inside=ub+dirF*2.5, HdF=Math.max(2.5,relief(inside)*(1.7+1.1*r()));
    if(acc<HdF*0.42) continue;
    acc=0;
    var hwF=HdF*(0.19+0.07*r())*stretch(ab), axis=ub+dirF*hwF, tipF=Math.min(ab+HdF,cU(axis)-0.15,cU(axis+dirF*hwF*0.6)-0.15), H2=tipF-ab;
    if(H2<1.5) continue;
    var tf=TINT[Math.floor(r()*3)]; conifer(axis*px,Y(tipF),H2*py,Math.min(hwF,H2*0.3*stretch(ab))*px,tf[0],true,tf[1]);
  }
  if(bare){ // a few stragglers thinning out above the tree line
    u=r()*4;
    while(u<360){ var hs=hU(u), ts=treeTop(u);
      if(hs>ts+1.2){ var up=Math.min(5,hs-ts-0.8)*Math.pow(r(),1.8), Hs=relief(u)*(0.7+0.7*r()), cs=o.style==='broadleaf'?false:(o.style==='conifer'?true:r()<0.7);
        var ws=Hs*(cs?0.34:0.7)*stretch(ts+up); (cs?conifer:broadleaf)(u*px,Y(ts+up),Hs*py,ws*px/2,S_BASE,true,S_HI); }
      u+=1.2+4*r();
    }
  }

  // 3. the forest itself: further rows of whole trees stepping down the slope, each row a little darker as it gets nearer,
  //    so the mass under the skyline is made of trees rather than a flat wall
  var TR=[[26,40,33],[23,37,36],[30,40,29]], DEPTH=[];
  for(var dk=1;dk<=4;dk++){ DEPTH.push(TR.map(function(c){ var fm=1-0.1*dk; return sprite(Math.round(c[0]*fm)+','+Math.round(c[1]*fm)+','+Math.round(c[2]*fm)); })); }
  for(var k=1;k<=8;k++){
    u=r()*3;
    while(u<360){
      var c2=cU(u), R=relief(u), Hd2=R*(1.5+1.3*r()), al=c2-R*(1.1*k+0.7*r()), con2=o.style==='conifer'?true:(o.style==='broadleaf'?false:r()<0.55);
      var wAz2=Hd2*(con2?0.3+0.1*r():0.62+0.28*r())*stretch(al), ti=Math.floor(r()*3);
      if(al>1.2) (con2?conifer:broadleaf)(u*px,Y(al),Hd2*py,wAz2*px/2,DEPTH[Math.min(3,k-1)][ti],true,TINT[ti][1]);
      u+=wAz2*(0.5+0.45*r());
    }
  }
  ctx.globalAlpha=1; ctx.restore();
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
  return ['[landscape]','name = '+nm,'author = Horizon Sweep','description = Measured horizon with generated wooded hills. Azimuths are from true north.',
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
