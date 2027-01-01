'use client';
import {useState, useEffect} from 'react';
import VortexCanvas from './vortex-canvas';
import ResearchNetwork from './research-network';
import {ArrowRight,Pause,Play} from 'lucide-react';

// Geometry is deliberately schematic. The proof's radial AND axial core scales shrink.
export function VortexExplorer({technical}:{technical:boolean}) {
  const [phase,setPhase]=useState(25),[playing,setPlaying]=useState(true);
  useEffect(() => { if (matchMedia('(prefers-reduced-motion: reduce)').matches) setPlaying(false); }, []);
  return <figure className="vortex-explorer">
    <div className="vortex-stage">
      <VortexCanvas concentration={phase} playing={playing}/>
      <div className="vortex-annotation annotation-left">RADIAL INFLOW</div>
      <div className="vortex-annotation annotation-right">RADIAL INFLOW</div>
      <div className="vortex-annotation annotation-top">AXIAL OUTFLOW</div>
      <div className="vortex-annotation annotation-bottom">AXIAL OUTFLOW</div>
      <div className="vortex-color-key"><i/><span>OUTER</span><span>INNER</span></div>
      <button className="vortex-pause icon-button" onClick={()=>setPlaying(!playing)} aria-label={playing?'Pause vortex particles':'Play vortex particles'}>{playing?<Pause size={14}/>:<Play size={14}/>}</button>
    </div>
    <label className="vortex-slider"><span>VORTEX CONCENTRATION <span>EARLIER → LATER</span></span><input aria-label="Vortex concentration" type="range" min="0" max="100" value={phase} onChange={e=>setPhase(Number(e.target.value))}/></label>
    <div className="vortex-readouts"><div><span>CORE SIZE</span><strong>{phase<25?'Broad':phase<65?'Narrowing':'Concentrated'} ↓</strong></div><div><span>VELOCITY SCALE</span><strong>{phase<25?'Rising':phase<65?'Faster':'Increasing'} ↑</strong></div><div><span>TOTAL ENERGY</span><strong>Bounded</strong></div></div>
    <figcaption className="viz-note">The core becomes narrower faster than it becomes shorter. Fluid spirals inward and escapes along the axis as the region of intense motion contracts. This schematic exaggerates the change in shape so it is easier to follow.</figcaption>
    {technical&&<div className="vortex-technical">Writing τ = T − t for the remaining time, the core scales satisfy ℓᵣ ∼ τ¹ᐟ² and ℓ𝓏 ∼ τ¹ᐟ²⁻ʰ, with 0 &lt; h &lt; 0.01. Their ratio tends to zero; the illustration exaggerates this gradual change in proportions.</div>}
  </figure>;
}

const researchStages=[
  {label:'Launch',text:'On September 1, groups began exploring alternative formulations of the problem.'},
  {label:'Euler',text:'After roughly 50 hours, nearly 100 agents produced an unforced Euler blowup argument.'},
  {label:'Refocus',text:'The effort shifted toward Navier–Stokes. Codex consolidated useful intermediate findings for other groups to build on.'},
  {label:'Argument',text:'A group of around 10,000 concurrent agents reached the Navier–Stokes argument after approximately 88 hours, on September 5.'},
  {label:'Lean',text:'GPT‑6 Astra then formalized and verified the argument in Lean over a further 17 hours.'}
];
export function AgentResearch() {
  const [stage,setStage]=useState(0), [paused,setPaused]=useState(false);
  useEffect(()=>{if(matchMedia('(prefers-reduced-motion: reduce)').matches)setPaused(true);},[]);
  const stats = [
    {number:'Many routes',label:'DIFFERENT PROBLEM VARIANTS'},
    {number:'~100',label:'AGENTS IN THE EULER GROUP'},
    {number:'Shared results',label:'FINDINGS PASSED BETWEEN GROUPS'},
    {number:'~10,000',label:'CONCURRENT NAVIER–STOKES AGENTS'},
    {number:'+17 hours',label:'TO FORMALIZE AND CHECK'}
  ];
  return <figure className="agent-research">
    <div className="figure-top"><span>SEPTEMBER 1–6, 2026</span><button className="research-pause" onClick={()=>setPaused(!paused)} aria-label={paused?'Play research animation':'Pause research animation'}>{paused?<Play size={13}/>:<Pause size={13}/>} {paused?'Play':'Pause'}</button></div>
    <div className="agent-field"><ResearchNetwork stage={stage} paused={paused}/><div className="agent-field-number" aria-live="polite"><strong>{stats[stage].number}</strong><span>{stats[stage].label}</span></div></div>
    <div className="research-stages" role="group" aria-label="Explore OpenAI’s research process">{researchStages.map((s,i)=><button key={s.label} aria-pressed={stage===i} onClick={()=>setStage(i)}><span>0{i+1}</span>{s.label}</button>)}</div>
    <div className="research-caption" aria-live="polite"><p>{researchStages[stage].text}</p><button onClick={()=>setStage((stage+1)%5)}>{stage===4?'Return to start':'Next step'}<ArrowRight size={15}/></button></div>
    <div className="research-totals"><div><strong>2.7 million</strong><span>MESSAGES</span></div><div><strong>130 billion</strong><span>OUTPUT TOKENS</span></div></div>
    <figcaption className="viz-note">Groups of nodes represent parallel searches; connecting lines represent shared findings. The sequence and totals follow OpenAI’s account, with the Euler work included in the 88-hour search. The diagram illustrates that organization rather than replaying recorded activity.</figcaption>
  </figure>;
}

export function ResearchContext(){return <div className="research-context"><div className="context-head"><span>RESULT</span><span>VISCOSITY</span><span>EXTERNAL FORCE</span></div>{[{who:'Alpöge & Buckmaster',name:'Euler',viscosity:'None',force:'Smooth force'},{who:'OpenAI',name:'Euler',viscosity:'None',force:'None'},{who:'OpenAI',name:'Navier–Stokes',viscosity:'Present',force:'Smooth force'}].map((r,i)=><div className={`context-row ${i===2?'highlight':''}`} key={r.who+r.name}><div><span>{r.who}</span><strong>{r.name}</strong></div><span>{r.viscosity}</span><span>{r.force}</span></div>)}</div>;}
