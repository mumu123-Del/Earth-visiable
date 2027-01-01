'use client';
import { useEffect, useRef, useState } from 'react';
import { Pause, Play, RotateCcw, MoveUpRight } from 'lucide-react';
import { Flow } from '@/lib/flow';

export default function FlowLab({compact=false, light=false}: {compact?:boolean;light?:boolean}) {
  const canvasRef=useRef<HTMLCanvasElement>(null);
  const simRef=useRef<Flow|null>(null);
  const [viscosity,setViscosity]=useState(12);
  const [playing,setPlaying]=useState(true);
  const config=useRef({viscosity,playing,light});
  const resetRef=useRef<(()=>void)|null>(null);
  const pointer=useRef<{x:number;y:number}|null>(null);
  useEffect(()=>{ config.current={viscosity,playing,light}; },[viscosity,playing,light]);
  useEffect(()=>{
    const canvas=canvasRef.current;
    if(!canvas) return;
    const ctx=canvas.getContext('2d'); if(!ctx) return;
    const sim=new Flow(48); sim.seed(); simRef.current=sim;
    let width=1,height=1,raf=0,last=0,visible=true,needsClear=true,lastTheme=config.current.light;
    let particles: {x:number;y:number;age:number;hue:number}[]=[];
    const init=()=>{
      sim.u.fill(0);sim.v.fill(0);sim.seed();needsClear=true;
      particles=Array.from({length:compact?2000:2600},(_,i)=>{
        const x=((i*0.61803398875)%1),y=((i*0.7548776662)%1);
        return {x,y,age:i%170,hue:35+x*230};
      });
    };
    resetRef.current=init;
    const resize=new ResizeObserver(()=>{
      const r=canvas.getBoundingClientRect();width=r.width;height=r.height;
      const ratio=Math.min(window.devicePixelRatio||1,2);
      canvas.width=Math.round(width*ratio);canvas.height=Math.round(height*ratio);
      ctx.setTransform(ratio,0,0,ratio,0,0);needsClear=true;
    }); resize.observe(canvas);
    const observer=new IntersectionObserver(([entry])=>{visible=entry.isIntersecting;});observer.observe(canvas);
    if(window.matchMedia('(prefers-reduced-motion: reduce)').matches) setPlaying(false);
    init();
    function frame(now:number) {
      raf=requestAnimationFrame(frame);
      if(!visible || document.hidden || now-last<30) return;
      last=now;
      const {playing:run,viscosity:vis,light:isLight}=config.current;
      const bg=isLight?'249,250,248':'9,12,16';
      if(lastTheme!==isLight){needsClear=true;lastTheme=isLight;}
      if(!run&&!needsClear)return;
      if(needsClear){ctx!.fillStyle=`rgb(${bg})`;ctx!.fillRect(0,0,width,height);needsClear=false;}
      if(run) {
        sim.step(.00005+Math.pow(vis/100,2)*.022);
        ctx!.fillStyle=`rgba(${bg},.085)`;ctx!.fillRect(0,0,width,height);
      }
      for(const p of particles) {
        const vx=sim.sample(sim.u,1+p.x*sim.n,1+p.y*sim.n),vy=sim.sample(sim.v,1+p.x*sim.n,1+p.y*sim.n);
        const nx=p.x+(run?vx*.025:0),ny=p.y+(run?vy*.025:0);
        ctx!.strokeStyle=`hsla(${p.hue},${isLight?72:78}%,${isLight?35:67}%,${Math.min(.85,.26+Math.hypot(vx,vy)*2)})`;
        ctx!.fillStyle=ctx!.strokeStyle;
        ctx!.lineWidth=1.05;ctx!.beginPath();ctx!.moveTo(p.x*width,p.y*height);ctx!.lineTo(nx*width,ny*height);ctx!.stroke();
        if(p.age%4===0) ctx!.fillRect(nx*width,ny*height,1.4,1.4);
        if(run){p.x=nx;p.y=ny;p.age++;}
        if(p.age>230||p.x<.01||p.x>.99||p.y<.01||p.y>.99){p.x=Math.random();p.y=Math.random();p.age=0;p.hue=35+p.x*230;}
      }
    }
    raf=requestAnimationFrame(frame);
    return ()=>{cancelAnimationFrame(raf);resize.disconnect();observer.disconnect();simRef.current=null;resetRef.current=null;};
  },[compact]);
  return <figure className={`flow-lab ${compact?'compact':''}`}>
    <div className="flow-canvas-wrap">
      <canvas ref={canvasRef} aria-label="An interactive two-dimensional fluid flow. Drag to stir; use the controls to change viscosity or pause." onPointerDown={e=>{const r=e.currentTarget.getBoundingClientRect();pointer.current={x:(e.clientX-r.left)/r.width,y:(e.clientY-r.top)/r.height};e.currentTarget.setPointerCapture(e.pointerId);setPlaying(true);}} onPointerMove={e=>{if(!pointer.current)return;const r=e.currentTarget.getBoundingClientRect();const x=(e.clientX-r.left)/r.width,y=(e.clientY-r.top)/r.height;simRef.current?.stir(x,y,Math.max(-2,Math.min(2,(x-pointer.current.x)*28)),Math.max(-2,Math.min(2,(y-pointer.current.y)*28)));pointer.current={x,y};}} onPointerUp={()=>{pointer.current=null;}} onPointerCancel={()=>{pointer.current=null;}} />
      <span className="canvas-hint"><MoveUpRight size={14}/> Drag through the flow</span>
    </div>
    <div className="flow-controls">
      <div className="control-buttons"><button className="icon-button" onClick={()=>setPlaying(v=>!v)} aria-label={playing?'Pause flow':'Play flow'}>{playing?<Pause size={16}/>:<Play size={16}/>}</button><button className="icon-button" aria-label="Reset flow" onClick={()=>{resetRef.current?.();setPlaying(true);}}><RotateCcw size={16}/></button></div>
      <label className="range-control"><span>VISCOSITY <strong>{viscosity<30?'LOW':viscosity<70?'MEDIUM':'HIGH'}</strong></span><input aria-label="Viscosity" type="range" min="0" max="100" value={viscosity} onChange={e=>setViscosity(Number(e.target.value))}/></label>
    </div>
    <figcaption>Two swirls turn in opposite directions. Drag through the flow to stir them; viscosity, the fluid’s internal friction, gradually slows them down. The Navier–Stokes problem asks whether that smoothing is always enough to prevent speeds in a three-dimensional model from growing without limit.</figcaption>
  </figure>;
}
