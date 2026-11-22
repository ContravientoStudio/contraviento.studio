/* Maneuver: how the yacht sails the page's course (no DOM: the page and tools/maneuverlab/lab.js both run it).

   The course is a rail: the tacking line with its corners rounded into real turns. While you scroll the yacht
   rides the rail, matching the scroll's speed and closing the gap gently; it never turns faster than yawMax, so it
   slows into every tack and gybe and catches up after (speed changes capped like a real yacht's). Between, it flies planned maneuvers, each a path from
   where it is to where it must be, run with a speed ramp:
     stop   the reader pauses: it glides on the course with the sheet half eased (a mouse-wheel gap ends here), then
            runs on along the line and rounds up head to wind right beside it (in irons on a tack corner when one is in
            reach), braking evenly, and always comes to rest inside the view.
     edge   whatever it is doing, it never drops out of the view: past the edge it is carried along the course there.
     start  from rest head to wind: the nose falls off slowly to a close reach, the sail fills, it accelerates
            and heads up onto the course (never right before a corner).
     turn   scroll reverses under way: up -> down bears away (never through the wind) and runs the course back
            on broad reaches, gybing at the corners; down -> up heads up onto the course.
     join   the reader scrolls again during a stop: straight back onto the course.
   The yacht never moves backwards. The sail follows the apparent wind: eased while slow, sheeted almost to the
   centreline once fast (land yachts sail with the apparent wind far forward), luffing head to wind.

   Use: const m = Maneuver({k, narrow});  m.build(pathPoints, viewH);  m.reset(ty);
        each frame: const s = m.step(dt, {ty, idleT, sd, scrollY});  // ty: page y the scroll asks for; sd +1 up, -1 down
        s: {x, y (page px), h (heading, 0 = into the wind, + = to the right), hv (h as drawn: turn rate capped), v (px/s), trim 0..1, boom
        (rad, relative to the hull), A (apparent wind angle), mode, kind}
   Tuning: tools/maneuverlab (lab.js runs scroll scripts, panels.py / render.py draw strobe maps). */
(function(root){
const TAU=Math.PI*2,D2R=Math.PI/180;
function wrap(a){a=(a+Math.PI)%TAU;if(a<0)a+=TAU;return a-Math.PI}
function sm(e0,e1,x){const k=Math.max(0,Math.min(1,(x-e0)/(e1-e0)));return k*k*(3-2*k)}
function clamp(v,a,b){return v<a?a:v>b?b:v}

function Maneuver(o){
  const k=o.k||1.75,narrow=!!o.narrow;
  const P=Object.assign({
    railR:(narrow?80:70)*k,   // radius of a tack / gybe on the rail
    yawMax:narrow?480:380,    // deg/s: it never turns faster than this, so it slows into every tight turn;
    yawRush:1.4,                // ...up to x this when it has fallen far behind a fast scroll (keeps it on screen)
    catchUp:3,                // 1/s: how fast it closes the gap to the scroll (it also matches the scroll's speed)
    lagMax:.3,                // x view height: beyond this the chase hardens
    vmax:2600,accRail:2200*k,decRail:2400*k, // speed changes on the rail stay yacht-like
    veTau:.3,                 // smoothing of the scroll speed (wheel ticks)
    idleT:.12,stopT:.4,       // seconds without scrolling: glide (sheet half eased, no turn), then round up and stop
    decGlide:900*k,
    revGap:30*k,startGap:12*k,
    decStop:1500*k,stopMin:30*k,stopMaxH:.4, // stopping: constant braking, distance capped at 0.4 view height
    stopView:.16,stopR0:18*k,stopR1:55*k, // ...it comes to rest at least this share of the view inside it; round-up radius range
    edge:24*k,urgZone:.2,     // last-resort push at the very edge; within urgZone x view height of the edge it is falling behind on, maneuvers hurry
    J:(narrow?75:100)*k,      // how far along the rail a maneuver rejoins it
    uR:(narrow?28:35)*k,      // turn-round radius
    pivotR:20*k,pivotV:120*k, // the nose falling off from head to wind: radius, speed cap until 60 deg off
    acc:1900*k,dec:1800*k,vStartMin:150*k,vCreep:22*k,
    ratio:1.5,vRef:320*k,     // yacht speed / true wind at full speed (apparent wind)
    // the sail conveys force (Diego 2026-11-22: "the sail looks loose"): sheet / boom snap, sheet held in on a glide
    // snap 1 = new, 0 = the rounds 4-6 feel (sheet 10-15/s, boom 7/s, tau 3-4/s, glide half eased)
    snap:1,sheetRate:32,boomRate:24,tauRate:10,glideSheetV:.3 // glide: sheet stays in while v > this x vRef; fills at 5-11 deg (was 9-19)
  },o.P||{});
  let R=null,SL=0,H=900,tt=0,TK=[],eTp=null,veT=0;let rush=0;const YAW=()=>P.yawMax*D2R*(1+(P.yawRush-1)*rush);
  const M={leash:0,hv:0,mode:'stopped',dir:1,e:0,ve:0,x:0,y:0,h:0,v:0,man:null,kind:'',trim:0,boom:0,A:0,tau:0,railT:9};

  /* ---- rail ---- */
  function build(path,viewH){
    H=viewH||H;const pts=[];
    const line=(ax,ay,bx,by)=>{const L=Math.hypot(bx-ax,by-ay),n=Math.max(1,Math.ceil(L/2));for(let i=1;i<=n;i++)pts.push([ax+(bx-ax)*i/n,ay+(by-ay)*i/n]);};
    let lx=path[0][0],ly=path[0][1];pts.push([lx,ly]);
    for(let i=1;i<path.length-1;i++){
      const A=path[i-1],B=path[i],C=path[i+1];
      let ux=B[0]-A[0],uy=B[1]-A[1];const l1=Math.hypot(ux,uy);let vx=C[0]-B[0],vy=C[1]-B[1];const l2=Math.hypot(vx,vy);
      if(l1<1e-6||l2<1e-6)continue;ux/=l1;uy/=l1;vx/=l2;vy/=l2;
      const th=Math.acos(clamp(ux*vx+uy*vy,-1,1));
      if(th<.03){line(lx,ly,B[0],B[1]);lx=B[0];ly=B[1];continue;}
      const tl=Math.min(P.railR*Math.tan(th/2),.48*l1,.48*l2),r=tl/Math.tan(th/2);
      const p1x=B[0]-ux*tl,p1y=B[1]-uy*tl,p2x=B[0]+vx*tl,p2y=B[1]+vy*tl;line(lx,ly,p1x,p1y);
      let nx=-uy,ny=ux;if(nx*vx+ny*vy<0){nx=-nx;ny=-ny;}
      const ox=p1x+nx*r,oy=p1y+ny*r,a0=Math.atan2(p1y-oy,p1x-ox),da=wrap(Math.atan2(p2y-oy,p2x-ox)-a0);
      const n=Math.max(2,Math.ceil(Math.abs(da)*r/2));for(let j=1;j<=n;j++){const a=a0+da*j/n;pts.push([ox+Math.cos(a)*r,oy+Math.sin(a)*r]);}
      lx=p2x;ly=p2y;
    }
    const Z=path[path.length-1];line(lx,ly,Z[0],Z[1]);
    const n=pts.length,X=new Float64Array(n),Y=new Float64Array(n),S=new Float64Array(n),Hd=new Float64Array(n),Wt=new Float64Array(n);
    let s=0;for(let i=0;i<n;i++){X[i]=pts[i][0];Y[i]=pts[i][1];if(i)s+=Math.hypot(X[i]-X[i-1],Y[i]-Y[i-1]);S[i]=s;}
    for(let i=0;i<n;i++){const a=Math.max(0,i-2),b=Math.min(n-1,i+2);Hd[i]=Math.atan2(X[b]-X[a],-(Y[b]-Y[a]));}
    // curvature (rad per px), smoothed: the yacht's speed is capped by yawMax / curvature
    const kr=new Float64Array(n);for(let i=1;i<n;i++)kr[i]=Math.abs(wrap(Hd[i]-Hd[i-1]))/Math.max(.5,S[i]-S[i-1]);
    for(let i=0;i<n;i++){let m=0;for(let j=Math.max(0,i-4);j<=Math.min(n-1,i+4);j++)m+=kr[j];Wt[i]=m/9;}
    // corners: where the heading is within 25 deg of the wind
    TK=[];for(let i=1;i<n;i++)if(Math.abs(Hd[i])<25*D2R&&!(Math.abs(Hd[i-1])<25*D2R)){let j=i;while(j<n&&Math.abs(Hd[j])<25*D2R)j++;TK.push({s:(S[i]+S[Math.min(n-1,j)])/2,len:S[Math.min(n-1,j)]-S[i]});i=j;}
    R={n,x:X,y:Y,s:S,h:Hd,w:Wt};SL=s;
  }
  function idx(arr,v,dec){const n=R.n;let lo=0,hi=n-1;
    if(!dec){if(v<=arr[0])return 0;if(v>=arr[hi])return hi;}else{if(v>=arr[0])return 0;if(v<=arr[hi])return hi;}
    while(hi-lo>1){const m=(lo+hi)>>1;if(dec?arr[m]>v:arr[m]<v)lo=m;else hi=m;}
    const a=arr[lo],b=arr[hi];return lo+(b===a?0:(v-a)/(b-a));}
  function at(fi){const i=Math.min(R.n-2,Math.max(0,Math.floor(fi))),u=clamp(fi-i,0,1),L=A=>A[i]+(A[i+1]-A[i])*u;
    return{x:L(R.x),y:L(R.y),s:L(R.s),kap:L(R.w),h:R.h[i]+wrap(R.h[i+1]-R.h[i])*u};}
  const atS=s=>at(idx(R.s,s)),atY=y=>at(idx(R.y,y,true));
  const railH=(p,dir)=>dir>0?p.h:wrap(p.h+Math.PI);

  /* ---- maneuver paths ---- */
  function arc(x,y,h,turn,r,out){out=out||[];const n=Math.max(2,Math.ceil(Math.abs(turn)*r/2)),dth=turn/n,ds=Math.abs(turn)*r/n;
    for(let j=0;j<n;j++){const hm=h+dth/2;x+=Math.sin(hm)*ds;y-=Math.cos(hm)*ds;h+=dth;out.push([x,y,h]);}return out;}
  function bez(x0,y0,h0,x3,y3,h3,a,b,out){out=out||[];
    const x1=x0+Math.sin(h0)*a,y1=y0-Math.cos(h0)*a,x2=x3-Math.sin(h3)*b,y2=y3+Math.cos(h3)*b;
    for(let j=1;j<=60;j++){const t=j/60,u=1-t;
      const x=u*u*u*x0+3*u*u*t*x1+3*u*t*t*x2+t*t*t*x3,y=u*u*u*y0+3*u*u*t*y1+3*u*t*t*y2+t*t*t*y3;
      const dx=3*u*u*(x1-x0)+6*u*t*(x2-x1)+3*t*t*(x3-x2),dy=3*u*u*(y1-y0)+6*u*t*(y2-y1)+3*t*t*(y3-y2);
      out.push([x,y,(dx*dx+dy*dy)>1e-9?Math.atan2(dx,-dy):h3]);}return out;}
  const last=p=>p.length?p[p.length-1]:[M.x,M.y,M.h];
  function make(kind,dir,pts,v0,next,sJ){
    pts.unshift([M.x,M.y,M.h]);const d=[0];for(let i=1;i<pts.length;i++)d.push(d[i-1]+Math.hypot(pts[i][0]-pts[i-1][0],pts[i][1]-pts[i-1][1]));
    const kp=pts.map((p,i)=>i?Math.abs(wrap(p[2]-pts[i-1][2]))/Math.max(.5,d[i]-d[i-1]):0);
    M.man={kind,dir,pts,d,kp,L:d[d.length-1]||1,t:0,dd:0,v:v0,v0:Math.max(v0,1),next,sJ,i:0};M.mode='man';M.kind=kind;
  }
  function joinS(s0,dir,J){ // a rail point J further on, moved past a corner if one is close after it
    let sJ=clamp(s0+dir*J,0,SL);
    for(const q of TK){const ds=(q.s-sJ)*dir;if(ds>-q.len/2&&ds<.8*J){sJ=clamp(q.s+dir*(q.len/2+.7*J),0,SL);break;}}
    return sJ;}
  function joinTo(x,y,h,sJ,dir,a,b,out){const pj=atS(sJ),hj=railH(pj,dir),ch=Math.hypot(pj.x-x,pj.y-y);bez(x,y,h,pj.x,pj.y,hj,ch*a,ch*b,out);}
  function planStop(){ // the sheet eases, it runs on along the course, then rounds up head to wind close to the line, braking evenly to rest
    const v0=Math.max(M.v,P.vCreep*2),dir=M.dir,brk=v0*v0/(2*P.decStop),Y0=M._scrollY;
    const room=dir>0?M.y-(Y0+P.stopView*H):(Y0+(1-P.stopView)*H)-M.y; // it comes to rest inside the view, never at its edge
    let L=clamp(Math.min(brk,Math.max(room,P.stopMin)),P.stopMin,P.stopMaxH*H);
    if(dir>0&&M.y-Y0>.6*H)L=Math.max(L,Math.min(M.y-(Y0+.55*H),P.stopMaxH*H)); // low in the view: it runs on up toward the middle before it stops
    if(dir<0&&M.y-Y0<.25*H)L=Math.max(L,Math.min((Y0+.32*H)-M.y,P.stopMaxH*H)); // high in the view on a run: runs on down first
    const pts=[],s0=M.mode==='rail'?M.e:atY(M.y).s,onRail=M.mode==='rail';
    // a tack corner within reach: stop in irons right on it (the line itself turns through the wind there)
    if(onRail&&dir>0)for(const q of TK){const ds=q.s-s0;if(ds>L*.45&&ds<Math.min(L*1.7,Math.max(room,P.stopMin))&&ds<P.stopMaxH*H){
      for(let d=2;d<ds;d+=2){const p=atS(s0+d);pts.push([p.x,p.y,p.h]);}const p=atS(q.s);pts.push([p.x,p.y,p.h]);
      const e=last(pts),tr=wrap(-e[2]);if(Math.abs(tr)>2*D2R)arc(e[0],e[1],e[2],tr,10*k,pts);
      make('stop',dir,pts,v0,'stopped');return;}}
    // else: along the line, then a short round-up (radius sized so the turn stays under yawMax as it slows)
    let Lc=L; // never round up on the far side of a corner (a gybe then a 180 = pinwheel)
    if(onRail)for(const q of TK){const ds=(q.s-s0)*dir;if(ds>0&&ds-q.len<Lc)Lc=Math.max(0,ds-q.len);}
    const h1=onRail?railH(atS(clamp(s0+dir*Math.min(L*.6,Lc),0,SL)),dir):M.h,ht=0,T=Math.abs(wrap(ht-h1));
    let rr=clamp(v0*v0*T/(Math.max(L,1)*Math.pow(P.yawMax*D2R,2)),P.stopR0,dir>0?P.stopR1:P.stopR0*1.6),Lr=T*rr;
    if(Lr>L*.8){rr=Math.max(4*k,L*.8/Math.max(T,.05));Lr=T*rr;}
    const Lline=onRail?Math.min(L-Lr,Lc):0;
    for(let d=2;d<Lline;d+=2){const p=atS(clamp(s0+dir*d,0,SL));pts.push([p.x,p.y,railH(p,dir)]);}
    const e=last(pts),tr=wrap(ht-e[2]),r2=onRail?rr:Math.max(rr,(L)/Math.max(T,.05));arc(e[0],e[1],e[2],tr,r2,pts);
    make('stop',dir,pts,v0,'stopped');
    // it sheds most of its speed on the line, so the round-up never whips round (<= 1.4 x yawMax at its start)
    const m=M.man,Lu=Math.max(1,m.L-Math.max(0,Lline));m.Lline=Math.max(0,Lline);m.vr=m.Lline<8*k?v0:Math.min(v0*Math.sqrt(Lu/m.L),(dir>0?1.4:.9)*P.yawMax*D2R*r2);
  }
  function planStart(dir,v0){ // the nose falls off to a close reach, the sail fills, it heads up onto the course
    const pr=atY(M.y);let sJ=joinS(pr.s,dir,P.J),pts,e,hb;
    for(let n=0;n<2;n++){ // fall off to the side of the leg it joins, a little freer than the course; push the join on until it is reachable without crossing the wind
      const pj=atS(sJ),hj=railH(pj,dir),side=dir<0&&Math.abs(M.h)>8*D2R?Math.sign(M.h):Math.sign(Math.sin(hj))||1;
      hb=side*(dir>0?Math.abs(hj)+20*D2R:Math.abs(hj));pts=arc(M.x,M.y,M.h,hb-M.h,dir>0?P.pivotR:P.pivotR*.4);e=last(pts); // hb - h unwrapped: never through dead downwind
      const br=Math.atan2(pj.x-e[0],-(pj.y-e[1]));if(dir<0||(Math.sign(br)===side&&Math.abs(br)>30*D2R))break;
      sJ=clamp(sJ+dir*P.J*.6,0,SL);}
    const pivotL=Math.abs(wrap(hb-M.h))*P.pivotR*(dir>0?1:.4);
    joinTo(e[0],e[1],e[2],sJ,dir,.3,.5,pts);
    make('start',dir,pts,v0||0,'rail',sJ);M.man.pivotL=(v0||0)<P.pivotV?pivotL:0;
  }
  function crossesWind(h,turn){return turn>0?(h<0&&h+turn>=0)||h+turn>=TAU:(h>0&&h+turn<=0)||h+turn<=-TAU;}
  function planTurn(nd){ // up -> down: bear away, never through the wind (a gybe if it must); down -> up: head up
    const pr=atY(M.y);let sJ=clamp(pr.s+nd*P.J,0,SL),turn=Math.PI,best=1e9;
    for(let f=.6;f<=3.01;f+=.2){const sc=clamp(pr.s+nd*P.J*f,0,SL),hc=railH(atS(sc),nd);let tc=wrap(hc-M.h);
      if(TK.some(q=>(q.s-pr.s)*nd>.6*P.J&&(sc-q.s)*nd>-q.len/2))continue; // only past a corner that comes up soon (else it loops back)
      if(nd<0&&crossesWind(M.h,tc))tc+=tc>0?-TAU:TAU;const cost=Math.abs(tc)+.15*f;if(cost<best){best=cost;sJ=sc;turn=tc;}}
    const r=clamp(M.v/(P.yawMax*D2R),P.uR,(narrow?.18:.08)*(o.W||1400)); // wide enough to keep some way (tight near the top of the view)
    const pts=arc(M.x,M.y,M.h,turn,r),e=last(pts),se=atY(e[1]).s;
    if((sJ-se)*nd<P.J*.5)sJ=clamp(se+nd*P.J*.8,0,SL); // the join stays ahead of where the turn ends
    joinTo(e[0],e[1],e[2],sJ,nd,.4,.5,pts);
    make('turn',nd,pts,M.v,'rail',sJ);M.man.pivotL=Math.abs(turn)*r; // pushed by the view edge: the turn itself plays out, the join after it is re-planned
  }
  function planJoin(dir){
    const pr=atY(M.y),sJ=joinS(pr.s,dir,P.J*.8),hj=railH(atS(sJ),dir);
    if(Math.cos(wrap(M.h-hj))<.35){planStart(dir,M.v);return;}
    const pts=[];joinTo(M.x,M.y,M.h,sJ,dir,.25,.3,pts);make('join',dir,pts,M.v,'rail',sJ);
  }
  function replanJoin(m){ // after being pushed by the view edge: a fresh smooth path from here back onto the course
    const sJ=joinS(atY(M.y).s,m.dir,P.J*.8),pts=[];joinTo(M.x,M.y,M.h,sJ,m.dir,.3,.4,pts);const v=m.v,kind=m.kind;
    make(kind,m.dir,pts,v,'rail',sJ);M.man.pivotL=0;}
  function kapAhead(s,dir,dist){const i0=idx(R.s,s),i1=idx(R.s,clamp(s+dir*dist,0,SL));let m=0;for(let i=Math.floor(Math.min(i0,i1));i<=Math.ceil(Math.max(i0,i1));i++)m=Math.max(m,R.w[Math.min(R.n-1,i)]);return m;}
  function toRail(dir,s,u){const p=atS(clamp(s,0,SL));Object.assign(M,{mode:'rail',kind:'',dir,e:p.s,ve:dir*u,x:p.x,y:p.y,h:railH(p,dir),v:u,man:null,railT:0});}

  /* ---- step ---- */
  function reset(ty){eTp=null;veT=0;const p=atY(ty);Object.assign(M,{mode:'stopped',dir:1,e:p.s,ve:0,x:p.x,y:p.y,h:0,hv:0,v:0,man:null,kind:'',trim:0,boom:0,tau:0,railT:9});}
  function step(dt,inp){
    tt+=dt;M._scrollY=inp.scrollY==null?M.y-H*.5:inp.scrollY;const eT=atY(inp.ty).s,idle=inp.idleT>P.idleT,sd=inp.sd||0;
    const vRaw=eTp===null?0:(eT-eTp)/Math.max(dt,1e-4);eTp=eT;veT+=(vRaw-veT)*Math.min(1,dt/P.veTau);
    // a jump no yacht could sail (scrollbar, End key): carried along the rail, under way
    if(Math.abs(inp.ty-M.y)>H*1.1){const d=inp.ty<M.y?1:-1;toRail(d,atY(inp.ty+d*H*.3).s,500*k);M.railT=9;}
    if(M.mode==='rail'){
      M.railT+=dt;const g=(eT-M.e)*M.dir,over=Math.max(0,Math.abs(g)-P.lagMax*H);rush=sm(.25*H,.45*H,Math.abs(g));
      let vd=clamp(veT*M.dir+g*P.catchUp*sm(0,.5,M.railT+.15),0,1.4*Math.abs(veT)+300*k)+over*4;vd=Math.min(vd,P.vmax);
      if(idle)vd=Math.min(vd,Math.max(0,M.v-P.decGlide*dt)); // the reader paused: glide
      const u=M.v,ka=kapAhead(M.e,M.dir,20*k+u*.3);if(ka>1e-4)vd=Math.min(vd,Math.max(P.vStartMin*.6,YAW()/ka)); // slow into a turn
      const sy=M.y-M._scrollY,low=M.dir>0?sy<.2*H:sy>.72*H; // near the edge it is sailing toward: no long glide
      M.v=u+clamp(vd-u,-(idle&&!low?P.decGlide:P.decRail)*dt,P.accRail*dt);M.ve=M.dir*M.v;
      M.e=clamp(M.e+M.ve*dt,0,SL);const p=atS(M.e);M.x=p.x;M.y=p.y;M.h=railH(p,M.dir);
      if(!idle&&g<-P.revGap&&sd===-M.dir&&(M.dir>0?M.e>P.J*.8:SL-M.e>P.J*.8))planTurn(-M.dir);
      else if(inp.idleT>P.stopT||idle&&low)planStop(); // downwind it glides on the line first (shorter round-up)
    }else if(M.mode==='man'){
      const m=M.man;m.t+=dt;rush=sm(.25*H,.45*H,Math.abs(eT-atY(M.y).s));
      if(m.kind==='stop'){const v0=m.v0,vr=m.vr==null?v0:m.vr,Ll=m.Lline||0;
        m.v=Math.max(P.vCreep,m.dd<Ll?Math.sqrt(Math.max(0,v0*v0-(v0*v0-vr*vr)*m.dd/Ll)):vr*Math.sqrt(Math.max(0,1-(m.dd-Ll)/Math.max(1,m.L-Ll))));}
      else{const g=(eT-atY(M.y).s)*m.dir;let vt=clamp(Math.abs(veT)*1.1+Math.max(0,g)*1.6,P.vStartMin,P.vmax);
        const sy=M.y-M._scrollY,urg=m.dir>0?sm((1-P.urgZone)*H,H,sy):1-sm(0,P.urgZone*H,sy); // about to be left behind by the view
        vt=Math.max(vt,Math.abs(veT)*(1+.6*urg));
        let acc=P.acc*Math.max(.45,M.trim)*(1+3*urg);if(m.kind==='turn')acc*=.7;
        if((m.kind==='start'||m.kind==='join')&&urg<.3){const ah=Math.abs(M.h);acc*=Math.max(.06,sm(22*D2R,50*D2R,ah));if(ah<22*D2R)vt=Math.min(vt,Math.max(P.pivotV,m.v));}
        m.v+=clamp(vt-m.v,-P.dec*dt,acc*dt);
        if(m.kind==='start'&&m.dd<m.pivotL&&urg<.3)m.v=Math.min(m.v,P.pivotV); // the nose falls off before it goes
        let ka=0;for(let j=m.i;j<m.d.length&&m.d[j]<m.dd+20*k+m.v*.3;j++)ka=Math.max(ka,m.kp[j]);
        if(ka>1e-4)m.v=Math.max(Math.min(m.v,P.vStartMin*.5),Math.min(m.v,m.v+(YAW()/ka-m.v)*Math.min(1,dt*8)));} // slow into a tight turn
      const want=m.dd+m.v*dt,d=Math.min(m.L,want);m.dd=d;
      while(m.i<m.d.length-2&&m.d[m.i+1]<d)m.i++;
      const i=m.i,q=m.pts,f=clamp((d-m.d[i])/Math.max(1e-6,m.d[i+1]-m.d[i]),0,1);
      M.x=q[i][0]+(q[i+1][0]-q[i][0])*f;M.y=q[i][1]+(q[i+1][1]-q[i][1])*f;M.h=wrap(q[i][2]+wrap(q[i+1][2]-q[i][2])*f);M.v=m.v;
      if(m.kind==='stop'&&!idle&&sd===m.dir&&(eT-atY(M.y).s)*m.dir>0){M.dir=m.dir;planJoin(m.dir);}
      else if(m.kind==='stop'&&!idle&&sd===-m.dir&&(eT-atY(M.y).s)*m.dir<-P.revGap&&(m.dir>0?atY(M.y).s>P.J*.8:SL-atY(M.y).s>P.J*.8))planStart(-m.dir,m.v); // scrolled back while stopping: bear away the other way
      else if(d>=m.L){if(m.next==='stopped'){M.mode='stopped';M.kind='';M.v=0;M.man=null;M.hStop=0;}
        else toRail(m.dir,m.sJ+m.dir*(want-m.L),m.v);} // the leftover distance carries over
    }else{
      M.h+=wrap((M.hStop||0)+2.5*D2R*Math.sin(tt*.55)-M.h)*Math.min(1,dt*1.5);M.v=0;
      const s0=atY(M.y).s,g=eT-s0,roomUp=SL-s0>P.J*.8,roomDown=s0>P.J*.8; // no maneuver toward an end of the course it cannot reach
      if(!idle&&sd>0&&g>P.startGap&&roomUp)planStart(1);else if(!idle&&sd<0&&g<-P.startGap&&roomDown)planStart(-1);
    }
    // never lost: outside the view it is carried along the course at the edge, under way in the scroll's direction
    if(inp.scrollY!=null){const top=inp.scrollY+P.edge,bot=inp.scrollY+H-P.edge;
      if(M.y<top||M.y>bot){const ye=M.y<top?top:bot,d=ye<M.y?1:-1,dy=ye-M.y;
        if(M.mode==='rail'&&M.dir===d){const pe=atY(ye);M.e=pe.s;M.x=pe.x;M.y=pe.y;M.h=railH(pe,d);M.v=Math.max(M.v,Math.abs(veT));M.ve=d*M.v;} // along the course: no jump
        else if(M.mode==='rail')planStop();
        if(M.mode==='man'){const m=M.man;for(const p of m.pts)p[1]+=dy;M.y+=dy;m.shift=(m.shift||0)+dy;
          if(m.kind!=='stop'&&m.dd>(m.pivotL||0)&&Math.abs(m.shift)>3)replanJoin(m);}
        else if(M.mode==='stopped')M.y+=dy;
        M.leash=(M.leash||0)+1;}}
    // the sheet: in on the rail; eased to stop; eased while the nose falls off, sheeted in as it bears away
    const m=M.man,u=m?Math.min(1,m.dd/m.L):0,ah=Math.abs(M.h);
    const sn=P.snap>0,tauT=M.mode==='rail'?(idle?(sn&&M.v>P.glideSheetV*P.vRef?1:.45):1):M.mode==='stopped'?0:m.kind==='stop'?1-sm(0,.4,u):m.kind==='start'?Math.max(sm(45*D2R,80*D2R,ah),m.dd>m.pivotL?1:0):1;
    M.tau+=(tauT-M.tau)*Math.min(1,dt*(sn?P.tauRate:tauT>M.tau?3:4));
    // apparent wind (true wind from straight up the page)
    const r=P.ratio*Math.min(1,M.v/P.vRef),hf=Math.atan2(r*Math.sin(M.h),1+r*Math.cos(M.h)),A=wrap(M.h-hf),aa=Math.abs(A);
    M.A=A;const eff=M.tau*(sn?sm(5*D2R,11*D2R,aa):sm(9*D2R,19*D2R,aa)); // snap: fills as soon as it is off the wind
    M.trim+=(eff-M.trim)*Math.min(1,dt*(sn?P.sheetRate:eff<M.trim?15:10));
    const bLoose=wrap(-A),bTrim=-(A>=0?1:-1)*Math.max(3*D2R,aa-13*D2R),bT=bLoose+wrap(bTrim-bLoose)*eff;
    M.boom=wrap(M.boom+wrap(bT-M.boom)*Math.min(1,dt*(sn?P.boomRate:7)));M.boom=clamp(M.boom,-85*D2R,85*D2R);
    const dhv=wrap(M.h-M.hv),cap=P.yawMax*D2R*3*dt;M.hv=wrap(M.hv+clamp(dhv,-cap,cap));
    return M;
  }
  return {build,reset,step,state:M,rail:()=>R,P,atY:y=>atY(y),length:()=>SL};
}
if(typeof module!=='undefined'&&module.exports)module.exports=Maneuver;else root.Maneuver=Maneuver;
})(typeof window!=='undefined'?window:globalThis);
