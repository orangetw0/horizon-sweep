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
  function mk(w,h){ var c=document.createElement('canvas'); c.width=w; c.height=h; return c; }
  var tr=rng((o.seed||1)+977);
  function sprite(rgb){ // three variants of one stroke: a soft-edged clump with broken, needle-like texture instead of a clean ellipse
    var col=rgb.split(',').map(Number), out=[];
    for(var v=0;v<3;v++){
      var c=mk(64,64), g=c.getContext('2d'), id=g.createImageData(64,64), d=id.data, G8=[], x, y;
      for(x=0;x<81;x++) G8.push(tr());
      for(y=0;y<64;y++) for(x=0;x<64;x++){
        var dx=(x-31.5)/32, dy=(y-31.5)/32, rr=Math.sqrt(dx*dx+dy*dy), fall=rr<0.55?1:Math.max(0,1-(rr-0.55)/0.45);
        var gx=x/8, gy=y/8, ix=Math.floor(gx), iy=Math.floor(gy), fx=gx-ix, fy=gy-iy;
        var vn=(G8[iy*9+ix]*(1-fx)+G8[iy*9+ix+1]*fx)*(1-fy)+(G8[(iy+1)*9+ix]*(1-fx)+G8[(iy+1)*9+ix+1]*fx)*fy;
        var al=fall*fall*Math.min(1,0.5+1.3*vn)*(0.8+0.2*tr()), lum=0.86+0.28*tr(), q=(y*64+x)*4;
        d[q]=Math.min(255,col[0]*lum); d[q+1]=Math.min(255,col[1]*lum); d[q+2]=Math.min(255,col[2]*lum); d[q+3]=Math.round(255*Math.max(0,Math.min(1,al*1.7)));
      }
      g.putImageData(id,0,0); out.push(c);
    }
    return out;
  }
  // five depths from 0 (near, crisp, dark) to 4 (far, pale with haze). d dark needles, m mid needles, l snow or lit tops, la its strength
  var NEAR=snow?[[25,30,31],[43,50,50],[168,173,180],0.85]:[[14,24,19],[26,41,31],[70,100,76],0.55];
  var FARC=snow?[[78,85,94],[86,93,102],[116,123,133],0.4]:[[42,54,55],[48,61,60],[62,79,74],0.3];
  var PAL=[0,1,2,3,4].map(function(i){ var f=i/4; function mx(k){ return [0,1,2].map(function(c){return Math.round(NEAR[k][c]+(FARC[k][c]-NEAR[k][c])*f);}).join(','); }
    return {d:sprite(mx(0)),m:sprite(mx(1)),l:sprite(mx(2)),la:NEAR[3]+(FARC[3]-NEAR[3])*f}; });
  var S_MASS=sprite(snow?'72,79,88':'38,50,50'), S_GHI=sprite(snow?'178,183,190':'30,40,28'), S_GSH=sprite(snow?'92,97,106':'9,12,9'),
      S_RHI=sprite(snow?'192,197,203':'98,106,110'), S_RSH=sprite(snow?'84,90,99':'20,24,28');
  var minR=Math.max(0.7,py*0.05), C=ctx;   // C is the canvas being drawn on: the image itself, or a layer awaiting blur
  // mode 0: tree stroke, dropped if it would cross the line (a bough cut short). mode 1: shading, slid down under the line.
  function stamp(sp,x,y,rx,ry,rot,a,mode){
    if(rx<minR) rx=minR; if(ry<minR) ry=minR;
    var cs=Math.cos(rot), sn=Math.sin(rot), ex=Math.abs(cs)*rx+Math.abs(sn)*ry, ey=Math.abs(sn)*rx+Math.abs(cs)*ry;
    var lim=Math.max(yLine(x-ex*0.8),yLine(x),yLine(x+ex*0.8))+ey*0.88;
    if(y<lim){ if(!mode&&lim-y>ey*0.5) return; y=lim; }
    var im=sp[(r()*sp.length)|0];
    C.globalAlpha=a;
    for(var w=-1;w<=1;w++){
      if(w===-1&&x+ex<=W) continue; if(w===1&&x-ex>=0) continue;
      C.setTransform(cs,sn,-sn,cs,x+w*W,y); C.drawImage(im,-rx,-ry,2*rx,2*ry);
    }
  }
  var n=Math.min(Math.max(W,720),2880);
  function under(drop){
    C.beginPath(); C.moveTo(-4,H+4); C.lineTo(-4,Y(hU(0)-drop(0)));
    for(i=0;i<=n;i++){u=i/n*360; C.lineTo(u*px,Y(hU(u)-drop(u)));}
    C.lineTo(W+4,Y(hU(0)-drop(0))); C.lineTo(W+4,H+4); C.closePath();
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
  function sFar(u){ return Math.min(6,Math.max(1.4,relief(u)*(0.6+0.8*G0))); }   // height of the far trees standing on the line
  function fillDrop(u){return sFar(u)*1.3*Gf(u);}
  // Near steep steps the dark backing is pulled back sideways, so the step is edged by boughs instead of a straight wall.
  var EN=1440, ero=null;
  if(G0>0){ ero=new Float32Array(EN);
    for(var e0=0;e0<EN;e0++){ var ue=e0*360/EN, ce=cU(ue), ew=Math.min(4,G0*sFar(ue)*0.6*stretch(ce)), mn=ce;
      for(var v0=0.25;v0<=ew;v0+=0.25){ var c1=cU(ue+v0), c2=cU(ue-v0); if(c1<mn) mn=c1; if(c2<mn) mn=c2; }
      ero[e0]=mn; } }
  function eU(u){ var x=((u%360)+360)%360*EN/360, i0=Math.floor(x), t=x-i0; i0%=EN; return ero[i0]+(ero[(i0+1)%EN]-ero[i0])*t; }
  function forestTop(u){ return Math.min(ero?eU(u):1e9,cU(u)-fillDrop(u)); }
  function forestDrop(u){return hU(u)-forestTop(u);}
  var g1=r()*TAU,g2=r()*TAU;
  function groundTop(u){ var a=u*Math.PI/180; return -1.6+0.7*Math.sin(3*a+g1)+0.4*Math.sin(8*a+g2); }   // far edge of the clearing

  ctx.save(); under(zero); ctx.clip();   // safety net only; strokes already stay below the line

  // 1. bare hillside behind the trees, where the horizon is gentle enough to be one
  var span=o.altTop-o.altBot, g;
  function grad(stops){ g=C.createLinearGradient(0,Y(o.altTop),0,Y(o.altBot)); stops.forEach(function(s){ g.addColorStop(Math.min(1,Math.max(0,(o.altTop-s[0])/span)),s[1]); }); return g; }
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
  function drawGround(){
  // 3. the ground: snow (or dark turf) from the nadir up to a gently rolling edge
  ctx.setTransform(1,0,0,1,0,0); ctx.globalAlpha=1;
  ctx.beginPath(); ctx.moveTo(-4,H+4);
  for(i=0;i<=720;i++){ u=i/2; ctx.lineTo(u*px,Y(Math.min(groundTop(u),hU(u)))); }
  ctx.lineTo(W+4,H+4); ctx.closePath();
  ctx.fillStyle=grad(snow?[[0,'rgb(128,134,144)'],[-7,'rgb(150,156,165)'],[-35,'rgb(124,129,138)'],[-90,'rgb(88,92,100)']]:[[0,'rgb(22,29,20)'],[-30,'rgb(15,20,13)'],[-90,'rgb(9,11,8)']]); ctx.fill();
  for(i=0;i<1400;i++){ var uf=r()*360, af=groundTop(uf)-0.4-Math.pow(r(),1.4)*80, zf=0.3+1.6*r();
    stamp(r()<0.5?S_GHI:S_GSH,uf*px,Y(af),zf*px*(1+Math.abs(af)/30),zf*py*0.14,(r()-0.5)*0.3,0.05+0.07*r(),1); }
  for(i=0;i<260;i++){ var ug=r()*360, ag=groundTop(ug)-1.5-Math.pow(r(),1.6)*70, sz=2+7*r();
    stamp(r()<0.5?S_GHI:S_GSH,ug*px,Y(ag),sz*px*(1+Math.abs(ag)/40),sz*py*0.16,(r()-0.5)*0.25,0.06+0.1*r(),1); }

  for(u=0;u<360;u+=1.3) stamp(S_GSH,u*px,Y(groundTop(u)-0.7),2.6*px,0.7*py,0,0.3,1);   // shade under the forest edge

  }

  // 4. trees
  var MOON=205;   // azimuth the moonlight comes from: trees are lit on that side and shaded on the other
  function spruce(u0,tip,base,hw,hz,spanD){
    var P=PAL[hz], lv=hz<=1?2:(hz===2?1:0), Ht=Math.max(1,tip-base), bottom=Math.max(base,tip-spanD), step=(lv===2?1.0:lv===1?1.4:1.9)*Math.max(1,Ht/34);
    var azT=(u0+o.leftAz-MOON)*Math.PI/180, sideLit=-Math.sin(azT), front=-Math.cos(azT);   // which side faces the moon, and how front-lit the tree is
    var lean=(r()-0.5)*0.05, nb=lv===0?2:3, nlev=Math.max(1,Math.floor((tip-bottom)/step)), j, side, k2;
    for(j=nlev;j>=0;j--){   // lowest whorl first, so each higher bough lies over the one below
      var a=tip-(j+0.2+0.4*r())*step, t=Math.max(0,(tip-a)/Ht), half=hw*(0.03+0.97*Math.pow(t,0.8)), st=stretch(a), xc=(u0+lean*(tip-a)*st)*px, y=Y(a);
      stamp(P.d,xc,y,Math.max(half*0.45*st*px,minR),step*py*1.1,0,1,0);
      for(side=-1;side<=1;side+=2){
        if(j>2&&r()<0.12) continue;
        // a bough leaves the trunk nearly level and droops more toward its tip
        var len=half*(0.5+0.8*r()), droop=0.18+0.35*t+0.3*r(), dx=len*st*px, dy=len*droop*py, seg=Math.sqrt(dx*dx+dy*dy)/nb;
        for(k2=0;k2<nb;k2++){ var f=(k2+0.55)/nb, bx=xc+side*dx*f, by=y+dy*f*f*1.25, rot=side*Math.atan2(2.5*dy*f,dx), th=step*py*(0.95-0.4*f);
          var lm=Math.max(0.12,Math.min(1,0.5+0.3*front+0.38*side*sideLit));
          stamp(r()<0.15+0.4*lm?P.m:P.d,bx,by,seg*0.95,th,rot,1,0);
          // snow lies in short clumps on top of the bough, heavier toward the outside
          if(r()<(lv?0.3+0.4*f:0.3*f+0.12)) stamp(P.l,bx+side*seg*(r()-0.3)*0.5,by-th*0.45,seg*(0.45+0.45*r()),th*(0.2+0.16*r()),rot,P.la*lm*(0.5+0.5*r()),0); }
      }
    }
  }
  // The forest is a wooded slope rising beyond the clearing. Trees on the line are the farthest: small and pale. Each row
  // further down the slope is nearer: larger, darker and crisper, ending in the big trees at the edge of the clearing.
  function szAt(u,D){ return Math.min(22,sFar(u)+D*0.42); }                   // tree height D degrees below the line
  function dropOf(u,k){ var D=0; for(var q=0;q<k;q++) D+=0.55*szAt(u,D); return D; }
  function edgeSize(c,g){ return Math.min(20,Math.max(4,(c-g)*0.4)); }
  var LF=[], LM=[], LN=[];   // far, middle and near trees, drawn as separate layers so distance can be thrown out of focus
  for(var k=0;k<30;k++){
    var any=false; u=r()*2;
    while(u<360){
      var c=cU(u), gq=groundTop(u), D=dropOf(u,k)*(k?0.9+0.2*r():1), sz=szAt(u,D)*(0.8+0.4*r()), tip=c-D, eg=edgeSize(c,gq), hw=sz*(0.17+0.08*r());
      if(c-gq>=9&&tip-sz*0.6>gq+eg*0.7){
        any=true;
        var hz=Math.round(4*Math.max(0,Math.min(1,1-D/Math.max(6,c-gq-eg))));
        if(k===0) tip-=sFar(u)*G0*0.9*r();
        (hz>=3?LF:hz===2?LM:LN).push([u,tip,tip-sz,hw,hz,sz*(k?0.85:1)]);
      }
      if(k===0){ var tq=Math.min(1,0.25+0.6*G0); u+=Math.max(0.4,2*hw*(0.03+0.97*Math.pow(tq,0.8))*stretch(c)*(0.75+0.5*r())); }
      else u+=Math.max(0.4,hw*2*stretch(tip)*(0.6+0.45*r()));
    }
    if(!any) break;
  }
  // the edge of the clearing: the nearest trees, standing on the ground. Planned here, drawn last; their shadows go on the snow first.
  var EDGE=[], SHADE=[];
  // Where the horizon is low they are the whole tree line.
  u=r()*2;
  while(u<360){
    var ce=cU(u), ge=groundTop(u);
    if(ce-ge<1.2){ u+=1; continue; }
    var low=ce-ge<9, se=low?(ce-ge)*(1-0.3*G0*r()):Math.min(edgeSize(ce,ge)*(0.8+0.45*r()),ce-ge-0.4);
    var be=ge-0.3-1.2*r(), te=low?ge+se:Math.min(ge+se,ce-0.2), he=(te-be)*(0.17+0.07*r());
    var azE=(u+o.leftAz-MOON)*Math.PI/180, toward=Math.cos(azE), sdx=Math.sin(azE)*(te-be)*0.9*px, sdy=Math.max(0.1,toward)*(te-be)*0.32*py;
    if(toward>-0.3) for(var qs=0;qs<4;qs++){ var fs=(qs+0.5)/4; SHADE.push([u*px+sdx*fs,Y(be)+sdy*fs+py*0.3,(te-be)*0.3*px,Math.max(0.5,he*0.5)*py*(1-0.4*fs),Math.atan2(sdy,sdx),0.2*(1-0.5*fs)]); }
    EDGE.push([u,te,be,he,low?(ce-ge<5?3:2):(r()<0.6?0:1),999]);
    u+=Math.max(0.4,he*2*(low?0.3+0.3*G0:0.5)*(0.7+0.6*r()));
  }
  var hasFilter=typeof ctx.filter==='string', scratch=null;
  function blurInto(src,b){   // lay a layer onto the image, blurred by b pixels and wrapped across the east seam
    ctx.setTransform(1,0,0,1,0,0); ctx.globalAlpha=1;
    var pad=Math.ceil(b*3)+1, P=mk(W+2*pad,H), g2=P.getContext('2d');
    g2.drawImage(src,pad,0); g2.drawImage(src,W-pad,0,pad,H,0,0,pad,H); g2.drawImage(src,0,0,pad,H,W+pad,0,pad,H);
    if(hasFilter){ ctx.filter='blur('+b.toFixed(2)+'px)'; ctx.drawImage(P,-pad,0); ctx.filter='none'; }
    else { var kq=Math.max(1.4,b*1.5), sw=Math.ceil((W+2*pad)/kq), sh=Math.ceil(H/kq), S2=mk(sw,sh), sg=S2.getContext('2d');
      sg.imageSmoothingEnabled=true; sg.drawImage(P,0,0,sw,sh); ctx.imageSmoothingEnabled=true; ctx.drawImage(S2,0,0,sw,sh,-pad,0,W+2*pad,H); }
    P.width=P.height=0;
  }
  function layer(list,blurDeg,pre){
    var b=blurDeg*py, q;
    if(b<0.35){ if(pre) pre(); for(q=0;q<list.length;q++) spruce.apply(null,list[q]); return; }
    if(!scratch) scratch=mk(W,H);
    C=scratch.getContext('2d'); C.setTransform(1,0,0,1,0,0); C.clearRect(0,0,W,H);
    if(pre) pre();
    for(q=0;q<list.length;q++) spruce.apply(null,list[q]);
    C.setTransform(1,0,0,1,0,0); C.globalAlpha=1; C=ctx; blurInto(scratch,b);
  }
  // focus is on the edge of the clearing: the far slope is softest, the middle distance slightly soft, the near trees sharp
  // the far layer also carries the dark interior of the forest, set below the line so treetops stand clear of it
  layer(LF,0.14,function(){
  var top=Math.max(prof.max,5);
  C.setTransform(1,0,0,1,0,0); C.globalAlpha=1;
  under(forestDrop); C.fillStyle=grad(snow?[[top,'rgb(72,79,88)'],[top*0.5,'rgb(46,52,57)'],[0,'rgb(24,28,30)']]:[[top,'rgb(38,50,50)'],[top*0.5,'rgb(24,35,31)'],[0,'rgb(11,16,13)']]); C.fill();
  for(u=0;u<360;u+=0.35){ var hb=forestTop(u), sb=stretch(hb); stamp(S_MASS,u*px,Y(hb)+py*0.15,0.55*px*sb,0.5*py,0,1,1); }
  });
  drawGround();
  for(var qh=0;qh<SHADE.length;qh++){ var sh=SHADE[qh]; stamp(S_GSH,sh[0],sh[1],sh[2],sh[3],sh[4],sh[5],1); }
  layer(LM,0.06); layer(LN,0);
  if(scratch) scratch.width=scratch.height=0;
  for(var qe=0;qe<EDGE.length;qe++) spruce.apply(null,EDGE[qe]);
  ctx.setTransform(1,0,0,1,0,0); ctx.globalAlpha=1; ctx.restore();
  // film grain over everything drawn, which takes the drawn look off flat areas; transparency is left untouched
  try{
    var idg=ctx.getImageData(0,0,W,H), dg=idg.data, sd=(((o.seed||1)*2654435761)>>>0)||1;
    for(var qg=0;qg<dg.length;qg+=4){ if(!dg[qg+3]) continue; sd^=sd<<13; sd^=sd>>>17; sd^=sd<<5;
      var nz=0.965+((sd>>>0)%1024)/1024*0.07; dg[qg]=Math.min(255,dg[qg]*nz); dg[qg+1]=Math.min(255,dg[qg+1]*nz); dg[qg+2]=Math.min(255,dg[qg+2]*nz); }
    ctx.putImageData(idg,0,0);
  }catch(e){}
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
