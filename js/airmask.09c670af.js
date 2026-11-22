/* AirMask: the shapes the page's air goes round, built from what is actually drawn.
   Images with transparency (the Upwind logo, award marks) block the air with their opaque pixels only,
   text blocks with their real line boxes (a short last line leaves the space beside it free), photos and
   buttons with their box. Everything is rasterized into a small screen-space grid, turned into a signed
   distance field (negative inside) and a wake field (how recently the wind passed something solid).

   Use: const m = AirMask({cell:5, wake:200, dir:'down'|'left'});
        m.rebuild(innerWidth, innerHeight, elements);          // after scroll / resize / image load
        const s = m.sample(x, y);  // {d: px to the nearest solid edge, nx, ny: outward normal, wk: 0..1}
   Element kinds (data-ob): "alpha" image alpha, "text" line boxes, "pill" rounded box, anything else = box. */
(function(){
function AirMask(o){
  o=o||{};
  const C=o.cell||5, WAKE=o.wake||200, dir=o.dir||'down', TP=o.textPad==null?4:o.textPad, BIG=1e9;
  let cv=document.createElement('canvas'), cx=cv.getContext('2d',{willReadFrequently:true});
  // pixels unreadable (page opened from disk = file://, or images from another origin): drawing an image taints the
  // canvas for good and getImageData throws every frame (no yacht, page frozen), so start over on a clean canvas
  // and block the air with each image's box instead of its pixels
  let boxesOnly=false;
  let gw=0,gh=0,solid=null,dOut=null,dIn=null,sd=null,wk=null;
  const out={d:BIG,nx:0,ny:0,wk:0};
  const rg=document.createRange();

  function textRects(el,list){
    const tw=document.createTreeWalker(el,NodeFilter.SHOW_TEXT);let n;
    while((n=tw.nextNode())){if(!n.nodeValue.trim())continue;rg.selectNodeContents(n);
      for(const r of rg.getClientRects())if(r.width>1&&r.height>1)list.push(r);}
  }
  function chamfer(src,want,d){ // distance (cells) from every cell to the nearest cell whose src === want
    const w=gw,h=gh,D=1.4142;
    for(let i=0;i<w*h;i++)d[i]=src[i]===want?0:BIG;
    for(let y=0;y<h;y++)for(let x=0;x<w;x++){const i=y*w+x;let v=d[i];if(!v)continue;
      if(x>0)v=Math.min(v,d[i-1]+1);
      if(y>0){v=Math.min(v,d[i-w]+1);if(x>0)v=Math.min(v,d[i-w-1]+D);if(x<w-1)v=Math.min(v,d[i-w+1]+D);}
      d[i]=v;}
    for(let y=h-1;y>=0;y--)for(let x=w-1;x>=0;x--){const i=y*w+x;let v=d[i];if(!v)continue;
      if(x<w-1)v=Math.min(v,d[i+1]+1);
      if(y<h-1){v=Math.min(v,d[i+w]+1);if(x<w-1)v=Math.min(v,d[i+w+1]+D);if(x>0)v=Math.min(v,d[i+w-1]+D);}
      d[i]=v;}
  }
  function rebuild(W,H,els,extra){
    const ngw=Math.ceil(W/C)+2,ngh=Math.ceil(H/C)+2;
    if(ngw!==gw||ngh!==gh||!cv.width){gw=ngw;gh=ngh;cv.width=gw;cv.height=gh;const n=gw*gh;
      solid=new Uint8Array(n);dOut=new Float32Array(n);dIn=new Float32Array(n);sd=new Float32Array(n);wk=new Float32Array(n);}
    cx.setTransform(1,0,0,1,0,0);cx.clearRect(0,0,gw,gh);cx.setTransform(1/C,0,0,1/C,0,0);cx.fillStyle='#fff';
    const M=120;
    for(const el of els){const r=el.getBoundingClientRect();
      if(r.bottom<-M||r.top>H+M||r.right<-M||r.left>W+M||r.width<2||r.height<2)continue;
      if(getComputedStyle(el).visibility==='hidden')continue;
      const k=el.dataset.ob;
      if(k==='alpha'&&el.tagName==='IMG'){
        if(boxesOnly)cx.fillRect(r.left,r.top,r.width,r.height);
        else if(el.complete&&el.naturalWidth){try{cx.drawImage(el,r.left,r.top,r.width,r.height)}catch(e){cx.fillRect(r.left,r.top,r.width,r.height)}}
      }else if(k==='text'){const l=[];textRects(el,l);for(const q of l)cx.fillRect(q.left-TP,q.top-TP*.4,q.width+2*TP,q.height+TP*.8);}
      else if(k==='pill'){cx.beginPath();if(cx.roundRect)cx.roundRect(r.left,r.top,r.width,r.height,r.height/2);else cx.rect(r.left,r.top,r.width,r.height);cx.fill();}
      else cx.fillRect(r.left,r.top,r.width,r.height);
    }
    if(extra)extra(cx);
    let px;try{px=cx.getImageData(0,0,gw,gh).data}catch(e){
      if(boxesOnly)throw e;
      boxesOnly=true;cv=document.createElement('canvas');cx=cv.getContext('2d',{willReadFrequently:true});gw=gh=0;
      return rebuild(W,H,els,extra);}
    const n=gw*gh;
    for(let i=0;i<n;i++)solid[i]=px[i*4+3]>90?1:0;
    chamfer(solid,1,dOut);chamfer(solid,0,dIn);
    for(let i=0;i<n;i++)sd[i]=(solid[i]?-(dIn[i]-.5):(dOut[i]-.5))*C;
    const fall=C/WAKE;
    if(dir==='down'){for(let x=0;x<gw;x++){let v=0;for(let y=0;y<gh;y++){const i=y*gw+x;v=solid[i]?1:Math.max(0,v-fall);wk[i]=v;}}}
    else{for(let y=0;y<gh;y++){let v=0;for(let x=gw-1;x>=0;x--){const i=y*gw+x;v=solid[i]?1:Math.max(0,v-fall);wk[i]=v;}}}
  }
  function at(a,fx,fy){ // bilinear, fx / fy in cell units (cell centres at integers)
    const x0=Math.floor(fx),y0=Math.floor(fy),tx=fx-x0,ty=fy-y0;
    if(x0<0||y0<0||x0>=gw-1||y0>=gh-1)return null;
    const i=y0*gw+x0;return (a[i]*(1-tx)+a[i+1]*tx)*(1-ty)+(a[i+gw]*(1-tx)+a[i+gw+1]*tx)*ty;
  }
  function sample(x,y){
    out.d=BIG;out.nx=0;out.ny=0;out.wk=0;if(!sd)return out;
    const fx=x/C-.5,fy=y/C-.5,d=at(sd,fx,fy);if(d===null)return out;
    out.d=d;out.wk=at(wk,fx,fy)||0;
    if(d<60){const ax=at(sd,fx+1,fy),bx=at(sd,fx-1,fy),ay=at(sd,fx,fy+1),by=at(sd,fx,fy-1);
      if(ax!==null&&bx!==null&&ay!==null&&by!==null){const gx=ax-bx,gy=ay-by,l=Math.hypot(gx,gy)||1;out.nx=gx/l;out.ny=gy/l;}}
    return out;
  }
  // debug: paint the solid cells (for checking the shapes)
  function paint(ctx,col){if(!solid)return;ctx.fillStyle=col||'rgba(233,162,90,.35)';
    for(let y=0;y<gh;y++)for(let x=0;x<gw;x++)if(solid[y*gw+x])ctx.fillRect(x*C,y*C,C,C);}
  return {rebuild,sample,paint,cell:C};
}
window.AirMask=AirMask;
})();
