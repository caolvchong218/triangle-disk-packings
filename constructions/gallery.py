#!/usr/bin/env python3
"""Build one self-contained Chinese gallery from index.json and certificates/."""
from decimal import Decimal, localcontext
from pathlib import Path
import json
import re


ROOT = Path(__file__).resolve().parent
ARCHIVE = "0543a2a6c79e78a96f5ec66b5d7b75659a24642d"
PI = Decimal("3.1415926535897932384626433832795028841971693993751")


def read_gallery():
    index = json.loads((ROOT / "index.json").read_text(encoding="utf-8-sig"))
    index += json.loads((ROOT / "extended.json").read_text(encoding="utf-8-sig"))
    items = []
    seen = set()
    for row in sorted(index, key=lambda item: item["n"]):
        n = row["n"]
        if type(n) is not int or n <= 0 or n in seen:
            raise ValueError(f"invalid or repeated case {n}")
        seen.add(n)
        obj = json.loads((ROOT / "certificates" / f"{n}.json").read_text(encoding="utf-8-sig"))
        cert = obj["certificate"]
        if (obj["case"] != {"n": n, "piece": "triangle", "container": "circle"}
                or obj["format"] != "packing-arena-submission-1"
                or cert.get("unit", "1") != "1"
                or len(cert["placements"]) != n):
            raise ValueError(f"unsupported certificate for n={n}")
        for p in cert["placements"]:
            if (any(not re.fullmatch(r"[+-]?(?:[0-9]+\.?[0-9]*|\.[0-9]+)", val)
                    for val in [p["x"], p["y"], p.get("turn", "0")])
                    or type(p.get("quarter", 0)) is not int or p.get("quarter", 0) not in range(4)):
                raise ValueError(f"expected decimal coordinates and turns for n={n}")
        with localcontext() as ctx:
            ctx.prec = 50
            radius = Decimal(row["radius"])
            old = Decimal(row["previous"]) if "previous" in row else None
            if not ((old is None or old > radius) and radius > 0 and radius == Decimal(cert["side"])):
                raise ValueError(f"inconsistent radius for n={n}")
            change = format(old - radius, "f") if old is not None else "—"
            fill = Decimal(100 * n) * Decimal(3).sqrt() / (4 * PI * radius * radius)
        items.append(dict(n=n, old=row.get("previous", "未列出"), radius=row["radius"], delta=change,
                          fill=f"{fill:.3f}", source=row["source_n"], author=row["author"],
                          deposit=row["deposit"], record=obj))
    if not items:
        raise ValueError("no improvements in index.json")
    return items


PAGE = r'''<!doctype html>
<html lang="zh-Hans">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<meta name="color-scheme" content="light">
<title>圆内正三角形装填 · 构型图集</title>
<style>
:root{--paper:#fafbf9;--ink:#152e42;--quiet:#586e7a;--edge:#d9e3e3;--teal:#087b73;--blue:#135b8e;--gutter:clamp(22px,2.55vw,48px);--ui:Inter,"Segoe UI","PingFang SC","Microsoft YaHei",system-ui,sans-serif;--num:"SFMono-Regular",Consolas,"Liberation Mono",monospace}
*{box-sizing:border-box}
body{margin:0;font:15px/1.55 var(--ui);background:var(--paper);color:var(--ink);font-variant-numeric:tabular-nums;-webkit-font-smoothing:antialiased}
a{color:var(--blue);text-decoration:underline;text-decoration-color:#a5c3d4;text-underline-offset:3px}
a:hover{text-decoration-color:currentColor}
button,select{font:inherit;color:inherit;cursor:pointer;touch-action:manipulation}
button{border:0;background:none;display:inline-flex;justify-content:center;align-items:center;padding:0}
button:disabled{color:#a4b5b8;cursor:default}
button:not(:disabled):hover,.picker:hover{background:#eef5f5}
button:focus-visible,select:focus-visible,a:focus-visible,canvas:focus-visible{outline:3px solid #2179b4;outline-offset:3px}
svg{display:block;flex:none}
.icon{width:19px;height:19px;stroke:currentColor;stroke-width:1.7;fill:none;stroke-linecap:round;stroke-linejoin:round}
.app{display:grid;grid-template-columns:minmax(0,1fr) clamp(368px,31vw,480px);grid-template-rows:76px minmax(650px,1fr);min-height:100vh;min-height:100svh}
header{display:flex;align-items:center;justify-content:space-between;gap:18px;padding:0 var(--gutter);grid-column:1/-1;border-bottom:1px solid var(--edge);background:#fff}
.title,.steps,.brand,.controls,.view,.outline,.meta,.headplate,.source-line,.caption,.select-wrap,.stat,.attribution,.subheading{display:flex;align-items:center}
.brand{gap:13px;min-width:0}
h1,h2,p,figure,dl,dd{margin:0}
h1{font-size:clamp(18px,1.4vw,24px);font-weight:680;letter-spacing:.035em;white-space:nowrap}
.title{gap:18px}
.count{padding-left:18px;border-left:1px solid #cfdadb;color:var(--quiet);font-size:14px;white-space:nowrap}
.logo{width:37px;height:37px}
.steps{gap:8px}
.nav,.picker,.view,.outline,.download{border:1px solid #ccdada;border-radius:9px;background:#fff}
.nav{height:40px;width:40px}
.picker{position:relative;display:flex;align-items:center}
.select-wrap{position:relative}
.select-wrap select{background:transparent;appearance:none;border:none;border-radius:8px;font-weight:620;min-width:132px;height:38px;letter-spacing:.01em;padding:0 38px 0 16px;font-size:16px}
.select-wrap .icon{position:absolute;right:12px;pointer-events:none;width:16px}
.slot{background:#f4f8f7;display:flex;flex-direction:column;position:relative}
.stage{position:relative;isolation:isolate;flex:1;min-height:0;overflow:hidden;background:radial-gradient(ellipse at 50% 45%,#fff 0%,#f1f6f5 100%)}
.stage:before{content:"";position:absolute;inset:0;background-image:radial-gradient(#b9cfce .75px,transparent .85px);background-size:21px 21px;background-position:center;opacity:.55}
#canvas{position:absolute;inset:0;display:block;width:100%;height:100%;touch-action:none;outline-offset:-4px}
#canvas[data-zoomed]{cursor:grab}
#canvas.drag{cursor:grabbing}
.controls{position:absolute;bottom:20px;left:var(--gutter);right:var(--gutter);justify-content:space-between;gap:8px;pointer-events:none}
.view,.outline{height:42px;pointer-events:auto;box-shadow:0 2px 6px #1a34390a;overflow:hidden}
.view button{height:100%;width:40px}
.view button:last-child{border-left:1px solid var(--edge);width:44px}
#zoom{font:600 14px var(--num);min-width:50px;text-align:center}
.outline{gap:10px;padding:0 14px;font-size:14px;white-space:nowrap}
.chroma{height:17px;width:20px;background:linear-gradient(60deg,#2369a2 0 48%,#80d3c1 49% 78%,#e88a57 79%);clip-path:polygon(50% 0,100% 100%,0 100%)}
.outline[aria-pressed="true"] .chroma{background:var(--ink);position:relative}
.outline[aria-pressed="true"] .chroma:after{content:"";position:absolute;inset:3px 2px 2px;background:#fff;clip-path:polygon(50% 0,100% 100%,0 100%)}
aside{padding:clamp(25px,4vh,48px) var(--gutter) clamp(24px,3.6vh,46px);border-left:1px solid var(--edge);background:#fff;display:flex;flex-direction:column;gap:clamp(20px,3vh,36px);min-width:0}
.headplate{justify-content:space-between;color:var(--quiet);font-size:14px}
.subheading{gap:10px;color:var(--teal);font-weight:620;letter-spacing:.12em}
.subheading:before{content:"";height:2px;width:26px;background:var(--teal)}
#position{font:14px var(--num);letter-spacing:.03em}
.meta{align-items:baseline;gap:14px;margin:10px 0 0}
h2{font-size:clamp(68px,6.1vw,94px);font-family:Georgia,"Times New Roman",serif;font-weight:400;letter-spacing:-.045em;line-height:1.03}
.unit-label{font-size:17px;font-weight:520;color:#354f5e}
.value-label{color:var(--quiet);font-size:15px}
#radius{font-size:clamp(27px,2.17vw,39px);color:var(--teal);font-weight:640;letter-spacing:-.035em;line-height:1.3;margin-top:3px}
dl{margin-top:18px;display:grid;gap:13px}
.stat{gap:12px;justify-content:space-between;flex-wrap:wrap;line-height:1.4}
dt{font-size:14px;color:var(--quiet)}
dd{font:16px var(--num)}
#delta{color:var(--teal)}
.track{height:6px;background:#e9efed;border-radius:4px;margin-top:10px;overflow:hidden}
#bar{height:100%;background:#399e92;border-radius:4px}
.status{padding:14px 0 0;border-top:1px solid var(--edge);color:var(--quiet);font-size:14px;line-height:1.8}
.download{width:100%;gap:9px;padding:11px 10px;font-weight:580;border-color:#b2c9cc;font-size:15px}
.attribution{flex-direction:column;align-items:stretch;gap:6px;margin-top:auto;color:var(--quiet);font-size:13px;line-height:1.7;overflow-wrap:anywhere}
.source-line{gap:6px;flex-wrap:wrap}
.attribution b{font-weight:600;color:var(--ink)}
.source-line .divider{color:#99afb3}
.archive{font-family:var(--num);font-size:13px}
#status-live{font-weight:500}
kbd{font:13px var(--num);color:#355262}
.tip{position:absolute;pointer-events:none;z-index:2;background:#112d43ef;color:white;border-radius:7px;padding:9px 13px;box-shadow:0 3px 9px #001a3426;white-space:nowrap;font:13px/1.7 var(--num)}
.tip b{font:550 13px var(--ui)}
.help{font-size:13px;color:var(--quiet)}
.mobile{display:none}
@media(min-width:1000px) and (max-height:790px){
.app{grid-template-rows:66px minmax(610px,1fr)}
aside{gap:18px;padding-top:21px;padding-bottom:19px}
h2{font-size:67px}
dl{gap:10px;margin-top:13px}
.status{padding-top:12px}
.attribution{gap:3px}
}
@media(max-width:999px) and (min-width:801px){
.app{grid-template-columns:minmax(0,1fr) 340px}
aside{gap:19px;padding-top:25px}
header{height:auto}
.count{display:none}
h2{font-size:64px}
.controls{bottom:14px;left:14px;right:14px}
}
@media(max-width:800px){
:root{--gutter:clamp(17px,5vw,34px)}
.app{display:flex;flex-direction:column;min-height:auto}
header{padding:13px var(--gutter);gap:10px;flex-wrap:wrap}
.brand{gap:9px}
h1{font-size:18px;letter-spacing:0}
.logo{width:31px;height:31px}
.count{display:none}
.steps{gap:6px}
.nav{width:38px;height:38px}
.select-wrap select{height:36px;min-width:112px;padding:0 30px 0 12px}
.slot{height:auto}
.stage{flex:none;height:clamp(285px,min(99vw,69svh),700px)}
.controls{position:static;justify-content:space-between;padding:8px var(--gutter) 14px}
.outline{padding:0 11px;font-size:13px;gap:7px}
.view button{width:38px}
#zoom{min-width:46px;font-size:13px}
.view button:last-child{width:40px}
aside{border-left:0;border-top:1px solid var(--edge);padding:22px var(--gutter) calc(28px + env(safe-area-inset-bottom));gap:19px}
h2{font-size:60px}
#radius{font-size:31px}
.meta{margin-top:6px}
.attribution{font-size:14px}
.help{display:none}
.mobile{display:block}
}
@media(max-width:485px){
header{display:grid;grid-template-columns:1fr;gap:10px}
.title{justify-content:space-between}
.count{display:block;font-size:12px;padding-left:0;border:0}
.steps{width:100%;justify-content:center;gap:10px}
.picker,.select-wrap,select{flex:1}
.select-wrap select{text-align:center;text-align-last:center}
.nav{width:48px}
}
@media(max-width:365px){
.count{display:none}
.outline{padding:0 8px}
.view button{width:32px}
span.chroma{display:none}
dd{font-size:14px}
}
</style>
</head>
<body>
<svg xmlns="http://www.w3.org/2000/svg" width="0" height="0" style="position:absolute" aria-hidden="true">
<defs>
<symbol id="left" viewBox="0 0 24 24"><path d="m14.5 5-7 7 7 7"/></symbol>
<symbol id="right" viewBox="0 0 24 24"><path d="m9.5 5 7 7-7 7"/></symbol>
<symbol id="down" viewBox="0 0 24 24"><path d="m5 9 7 7 7-7"/></symbol>
<symbol id="plus" viewBox="0 0 24 24"><path d="M5 12h14M12 5v14"/></symbol>
<symbol id="minus" viewBox="0 0 24 24"><path d="M5 12h14"/></symbol>
<symbol id="reset" viewBox="0 0 24 24"><path d="M4 5v5h5M4 10a8.5 8.5 0 1 1 1.6 7.5"/></symbol>
<symbol id="download" viewBox="0 0 24 24"><path d="M12 3v12m-5-5 5 5 5-5M4 15v5h16v-5"/></symbol>
</defs></svg>
<div class="app">
<header>
  <div class="title">
    <div class="brand">
      <svg class="logo" viewBox="0 0 40 40" aria-hidden="true"><circle cx="20" cy="20" r="18.7" fill="#f8fcfa" stroke="#205169" stroke-width="1.5"/><path d="M20 3 5.28 28.5 20 20Z" fill="#21699e"/><path d="M20 3 34.72 28.5 20 20Z" fill="#72cbba"/><path d="M5.28 28.5 34.72 28.5 20 20Z" fill="#e98954"/></svg>
      <h1>圆内正三角形装填</h1>
    </div>
    <span class="count" id="count"></span>
  </div>
  <nav class="steps" aria-label="切换构型">
    <button class="nav" id="prev" aria-label="上一组" title="上一组（←）"><svg class="icon"><use href="#left"/></svg></button>
    <div class="picker"><div class="select-wrap"><select id="pick" aria-label="选择三角形数量"></select><svg class="icon" aria-hidden="true"><use href="#down"/></svg></div></div>
    <button class="nav" id="next" aria-label="下一组" title="下一组（→）"><svg class="icon"><use href="#right"/></svg></button>
  </nav>
</header>
<figure class="slot" aria-label="可缩放的三角形装填构型">
  <div class="stage" id="stage">
    <canvas id="canvas" tabindex="0" aria-label="圆盘构型，可用加减键缩放，用 Shift 加方向键平移"></canvas>
    <div class="tip" id="tip" hidden></div>
  </div>
  <div class="controls">
    <button class="outline" id="outline" aria-pressed="false" title="切换朝向着色与线框（C）"><span class="chroma"></span><span id="mode">按朝向着色</span></button>
    <div class="view" role="group" aria-label="视图">
      <button id="zoomOut" aria-label="缩小" title="缩小（−）"><svg class="icon"><use href="#minus"/></svg></button>
      <output id="zoom">100%</output>
      <button id="zoomIn" aria-label="放大" title="放大（+）"><svg class="icon"><use href="#plus"/></svg></button>
      <button id="resetView" aria-label="重置视图" title="重置视图（0）"><svg class="icon"><use href="#reset"/></svg></button>
    </div>
  </div>
</figure>
<aside>
  <section aria-live="polite" aria-atomic="true">
    <div class="headplate"><span class="subheading">构型图版</span><span id="position"></span></div>
    <div class="meta"><h2 id="pieces"></h2><span class="unit-label">块正三角形 · 边长 1</span></div>
  </section>
  <section aria-label="半径与填充率">
    <div class="value-label">可行半径上界</div><p id="radius"></p>
    <dl>
      <div class="stat"><dt>存档半径</dt><dd id="old"></dd></div>
      <div class="stat"><dt>半径缩小量</dt><dd id="delta"></dd></div>
      <div class="stat"><dt>面积填充率</dt><dd id="fill"></dd></div>
    </dl>
    <div class="track" aria-hidden="true"><div id="bar"></div></div>
  </section>
  <p class="status">可行上界，尚未证明最优，未提交排行榜。</p>
  <button class="download" id="save"><svg class="icon"><use href="#download"/></svg>下载本组坐标（JSON）</button>
  <p class="help">用 <kbd>←</kbd> <kbd>→</kbd> 切换构型，滚轮缩放，拖动平移。按 <kbd>0</kbd> 复位，悬停查看单块坐标。</p>
  <p class="help mobile">双指缩放，拖动平移。轻触单块可查看重心坐标。</p>
  <div class="attribution">
    <div><b>起始构型</b>　<span id="author"></span></div>
    <p><a id="seed" target="_blank" rel="noopener noreferrer"></a><span id="seedCase"></span>，经 OpenAI Codex 重新优化。</p>
    <div class="source-line"><a id="source" target="_blank" rel="noopener noreferrer">原始记录</a><span class="divider">·</span><a class="archive" id="archive" target="_blank" rel="noopener noreferrer">0543a2a</a><span class="divider">·</span><a href="https://creativecommons.org/licenses/by/4.0/" target="_blank" rel="noopener noreferrer">CC BY 4.0</a></div>
  </div>
</aside>
</div>
<script type="application/json" id="records">__RECORDS__</script>
<script>
'use strict';
const $=id=>document.getElementById(id);
const records=JSON.parse($('records').textContent);
const archive='__ARCHIVE__';
const repo='https://github.com/Darkstorme697/PackingArena-Verify/';
const recordURL=n=>repo+'blob/'+archive+'/data/records/triincir/'+n+'.json';
const canvas=$('canvas'), ctx=canvas.getContext('2d'), stage=$('stage'), tip=$('tip');
const TAU=2*Math.PI, RT=Math.sqrt(3), ZMAX=16;
const clamp=(v,a,b)=>Math.max(a,Math.min(v,b));
const dot=(n)=>String(n).padStart(2,'0');
const isMobile=matchMedia('(max-width:800px)');
const stops=[[34,102,156],[61,147,175],[242,156,93],[225,181,85],
             [125,204,186],[67,169,154],[234,137,87],[118,133,170]];
function tone(deg){
  const u=((deg+7)%120+120)%120/15, i=Math.floor(u), f=u-i;
  const a=stops[i],b=stops[(i+1)%stops.length];
  return 'rgb('+a.map((c,j)=>Math.round(c+(b[j]-c)*f)).join(',')+')';
}
let index=0, triangles=[], radius=0, scale=1, ox=0, oy=0, width=1, height=1, base=1;
let lines=false, hover=-1, frame=0;
const points=new Map();
function unpack(p,i){
  const t=Number(p.turn||'0'), denom=1+t*t;
  let c=(1-t*t)/denom, s=2*t/denom;
  for(let j=0;j<(p.quarter||0);j++) [c,s]=[-s,c];
  const x=Number(p.x), y=Number(p.y), angle=((Math.atan2(s,c)*360/TAU)%120+120)%120;
  const corners=[[1/RT,0],[-1/(2*RT),.5],[-1/(2*RT),-.5]]
    .map(([u,v])=>[x+c*u-s*v,y+s*u+c*v]);
  return {x,y,corners,angle,color:tone(angle),i};
}
function clampPan(){
  if(scale<=1.00000001){scale=1; ox=oy=0;return}
  const m=base*(scale-1);
  ox=clamp(ox,-m,m);oy=clamp(oy,-m,m);
}
function requestDraw(){
  if(!frame) frame=requestAnimationFrame(()=>{frame=0;draw()});
}
function hideTip(){
  if(hover!==-1){hover=-1;requestDraw()}
  tip.hidden=true;
}
function resize(){
  const box=stage.getBoundingClientRect(),old=base;
  width=box.width;height=box.height;
  const margin=isMobile.matches?13:Math.min(27,Math.max(18,width*.025));
  base=Math.max(1,Math.min(width,height)/2-margin);
  if(!isMobile.matches){
    // Keep the fitted circle clear of overlay controls on square windows.
    for(const control of document.querySelectorAll('.controls > *')){
      const a=control.getBoundingClientRect();
      const x=box.left+width/2,y=box.top+height/2;
      const distance=Math.hypot(clamp(x,a.left,a.right)-x,clamp(y,a.top,a.bottom)-y);
      base=Math.max(1,Math.min(base,distance-12));
    }
  }
  ox*=base/old;oy*=base/old;clampPan();
  const ratio=Math.max(1,Math.min(3,window.devicePixelRatio||1));
  canvas.width=Math.round(width*ratio);canvas.height=Math.round(height*ratio);
  hideTip();requestDraw();
}
function draw(){
  if(!triangles.length)return;
  const X=width/2+ox,Y=height/2+oy,R=base*scale,S=R/radius;
  ctx.setTransform(canvas.width/width,0,0,canvas.height/height,0,0);
  ctx.clearRect(0,0,width,height);
  ctx.beginPath();ctx.arc(X,Y,R,0,TAU);
  ctx.fillStyle='#fff';ctx.fill();
  ctx.strokeStyle='#204a61';ctx.lineWidth=1.35;ctx.stroke();
  ctx.save();
  ctx.beginPath();ctx.arc(X,Y,R-.25,0,TAU);ctx.clip();
  ctx.lineJoin='round';
  const lineWidth=lines?1.04:clamp(S*.014,.55,1.45);
  for(const tr of triangles){
    const px=tr.x*S+X,py=Y-tr.y*S,pad=S/RT;
    if(px+pad<0||py+pad<0||px-pad>width||py-pad>height)continue;
    const v=tr.corners;
    ctx.beginPath();ctx.moveTo(X+S*v[0][0],Y-S*v[0][1]);
    ctx.lineTo(X+S*v[1][0],Y-S*v[1][1]);
    ctx.lineTo(X+S*v[2][0],Y-S*v[2][1]);ctx.closePath();
    if(!lines||tr.i===hover){
      ctx.fillStyle=tr.i===hover?'#f5bd52':tr.color;ctx.fill();
    }
    ctx.lineWidth=lineWidth;ctx.strokeStyle=lines?'#2d5b71':'rgba(255,255,255,.88)';ctx.stroke();
  }
  ctx.restore();
  if(scale===1){
    ctx.lineWidth=1;
    for(let k=0;k<72;k++){
      const a=TAU*k/72,c=Math.cos(a),s=Math.sin(a);
      const len=k%18===0?10:k%6===0?7:3;
      ctx.strokeStyle=len>=7?'#7898a2':'#afc6ca';
      ctx.beginPath();ctx.moveTo(X+(R+4)*c,Y+(R+4)*s);
      ctx.lineTo(X+(R+4+len)*c,Y+(R+4+len)*s);ctx.stroke();
    }
  }
  $('zoom').textContent=Math.round(100*scale)+'%';
  $('zoomIn').disabled=scale>=ZMAX;$('zoomOut').disabled=scale<=1;
  $('resetView').disabled=scale===1&&ox===0&&oy===0;
  canvas.toggleAttribute('data-zoomed',scale>1);
}
function reset(){scale=1;ox=oy=0;hideTip();requestDraw()}
function choose(i,writeHash=true){
  index=clamp(i,0,records.length-1);
  const r=records[index];
  triangles=r.record.certificate.placements.map(unpack);
  radius=Number(r.radius);
  $('pick').value=r.n;
  $('prev').disabled=index===0;$('next').disabled=index===records.length-1;
  $('position').textContent=dot(index+1)+' / '+dot(records.length);
  $('pieces').textContent=r.n;
  for(const tag of ['old','radius','delta','author'])$(tag).textContent=r[tag];
  $('bar').style.width=r.fill+'%';$('fill').textContent=r.fill+'%';
  $('source').href=r.n>1000?repo+'tree/'+archive+'/data/records/triincir':recordURL(r.n);
  $('source').textContent=r.n>1000?'存档目录':'同数量存档';
  $('seed').href=recordURL(r.source);
  $('seed').textContent='Packing Arena · '+r.deposit;
  $('seedCase').textContent=r.n===r.source?'':'（起点为 '+r.source+' 块）';
  canvas.setAttribute('aria-label',r.n+' 块单位正三角形，圆盘半径 '+r.radius+'。加减键缩放，Shift 加方向键平移。');
  document.title=r.n+' 块 · 圆内正三角形装填';
  reset();
  if(writeHash){
    try{history.replaceState(null,'','#n='+r.n)}catch(_){}
  }
}
function locationChoice(){
  const n=Number(new URLSearchParams(location.hash.slice(1)).get('n')||200);
  const i=records.findIndex(row=>row.n===n);
  choose(i===-1?Math.max(0,records.findIndex(row=>row.n===200)):i,false);
}
function zoom(f,x=width/2,y=height/2,dx=0,dy=0){
  const prev=scale;
  scale=clamp(scale*f,1,ZMAX);
  const k=scale/prev;
  ox=(ox+width/2-x)*k+(x-width/2)+dx;
  oy=(oy+height/2-y)*k+(y-height/2)+dy;
  hideTip();clampPan();requestDraw();
}
function local(e){
  const box=canvas.getBoundingClientRect();
  return {x:e.clientX-box.left,y:e.clientY-box.top};
}
function inspect(x,y){
  const S=base*scale/radius,wx=(x-width/2-ox)/S,wy=(height/2+oy-y)/S;
  let tr=null;
  for (const q of triangles){
    if((q.x-wx)**2+(q.y-wy)**2>1/3) continue;
    if(q.corners.every(([a,b],j)=>{
      const [c,d]=q.corners[(j+1)%3];return (c-a)*(wy-b)-(d-b)*(wx-a)>=-1e-12;
    })){tr=q;break}
  }
  if(!tr){hideTip();return}
  if(tr.i!==hover){
    hover=tr.i;requestDraw();
    tip.innerHTML='<b>第 '+(tr.i+1)+' 块 · 重心</b><br>('+tr.x.toFixed(5)+', '+tr.y.toFixed(5)+')';
  }
  tip.hidden=false;
  tip.style.left=clamp(x+16,5,width-tip.offsetWidth-5)+'px';
  tip.style.top=clamp(y-tip.offsetHeight-13,5,height-tip.offsetHeight-5)+'px';
}
let moved=false, start=null;
function pair(){
  const [a,b]=points.values();
  return {x:(a.x+b.x)/2,y:(a.y+b.y)/2,d:Math.hypot(a.x-b.x,a.y-b.y)};
}
canvas.addEventListener('pointerdown',e=>{
  if(e.button!==0||points.size>=2)return;
  const pt=local(e);
  if(!points.size){start=pt;moved=false}else moved=true;
  points.set(e.pointerId,pt);canvas.setPointerCapture(e.pointerId);hideTip();
  if(scale>1)canvas.classList.add('drag');
});
canvas.addEventListener('pointermove',e=>{
  const pt=local(e), old=points.get(e.pointerId);
  if(!old){if(e.pointerType==='mouse'&&!points.size)inspect(pt.x,pt.y);return}
  if(points.size===2){
    const a=pair();points.set(e.pointerId,pt);const b=pair();
    if(a.d>2&&b.d>2)zoom(b.d/a.d,a.x,a.y,b.x-a.x,b.y-a.y);
  }else{
    if(Math.hypot(start.x-pt.x,start.y-pt.y)>4)moved=true;
    points.set(e.pointerId,pt);if(moved)zoom(1,pt.x,pt.y,pt.x-old.x,pt.y-old.y);
  }
});
function release(e){
  if(!points.has(e.pointerId))return;
  const pt=points.get(e.pointerId);points.delete(e.pointerId);
  if(points.size===0){
    canvas.classList.remove('drag');
    if(!moved&&e.type==='pointerup')inspect(pt.x,pt.y);
  }
}
for(const evt of ['pointerup','pointercancel','lostpointercapture'])canvas.addEventListener(evt,release);
canvas.addEventListener('pointerleave',e=>{if(e.pointerType==='mouse'&&!points.size)hideTip()});
canvas.addEventListener('dblclick',e=>{const p=local(e);if(scale>=ZMAX)reset();else zoom(2,p.x,p.y)});
canvas.addEventListener('wheel',e=>{
  if(e.ctrlKey||e.metaKey)return;
  e.preventDefault();
  const p=local(e),dy=e.deltaY*(e.deltaMode===1?16:e.deltaMode===2?height:1);
  zoom(Math.exp(-clamp(dy,-300,300)*.0026),p.x,p.y);
},{passive:false});
$('count').textContent=records.length+' 组构型';
$('archive').href=repo+'tree/'+archive;
$('archive').title=archive;
for(const r of records)$('pick').add(new Option('n = '+r.n,r.n));
$('pick').onchange=e=>choose(e.target.selectedIndex);
$('prev').onclick=()=>choose(index-1);$('next').onclick=()=>choose(index+1);
$('zoomIn').onclick=()=>zoom(Math.SQRT2);$('zoomOut').onclick=()=>zoom(1/Math.SQRT2);
$('resetView').onclick=reset;
$('outline').onclick=()=>{
  lines=!lines;$('outline').setAttribute('aria-pressed',String(lines));
  $('mode').textContent=lines?'线框图':'按朝向着色';hideTip();requestDraw();
};
$('save').onclick=()=>{
  const r=records[index],a=document.createElement('a');
  const file=new Blob([JSON.stringify(r.record,null,2)+'\n'],{type:'application/json'});
  a.href=URL.createObjectURL(file);a.download='triincir-'+r.n+'.json';
  document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),2000);
};
document.addEventListener('keydown',e=>{
  if(e.metaKey||e.altKey||e.ctrlKey||e.target.tagName==='SELECT')return;
  const key=e.key;
  if(e.shiftKey&&key.startsWith('Arrow')){
    zoom(1,width/2,height/2,key==='ArrowRight'?-45:key==='ArrowLeft'?45:0,
         key==='ArrowDown'?-45:key==='ArrowUp'?45:0);
  }else if(key==='ArrowLeft')choose(index-1);
  else if(key==='ArrowRight')choose(index+1);
  else if(key==='+'||key==='=')zoom(Math.SQRT2);
  else if(key==='-'||key==='_')zoom(1/Math.SQRT2);
  else if(key==='0'||key==='Home')reset();
  else if(key==='Escape')hideTip();
  else if(key.toLowerCase()==='c')$('outline').click();
  else return;
  e.preventDefault();
});
window.addEventListener('hashchange',locationChoice);
new ResizeObserver(resize).observe(stage);
window.addEventListener('resize',resize);
locationChoice();resize();
</script>
</body>
</html>
'''


def main():
    rows = read_gallery()
    payload = json.dumps(rows, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    html = PAGE.replace("__ARCHIVE__", ARCHIVE).replace("__RECORDS__", payload)
    path = ROOT / "gallery.html"
    path.write_text(html, encoding="utf-8", newline="\n")
    print(f"{path.name}: {len(rows)} cases, {path.stat().st_size:,} bytes")


if __name__ == "__main__":
    main()
