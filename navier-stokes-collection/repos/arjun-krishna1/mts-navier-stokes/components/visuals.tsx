'use client';
import {useState} from 'react';
import {Check,ChevronDown} from 'lucide-react';
const stages=[
  {title:'Construction',description:'Specify the velocity, pressure, and force, then establish the estimates that connect them. For this problem, the argument must control the force while allowing velocity to diverge.'},
  {title:'Formalization',description:'Express the theorem, definitions, and intermediate lemmas in Lean. Each dependency becomes explicit, including steps that a written proof might leave to its reader.'},
  {title:'Verification',description:'The checking kernel verifies that the proof term establishes the stated theorem from its assumptions. Automated search can propose many routes, but the accepted term must satisfy the same logical rules.'},
  {title:'Interpretation',description:'Researchers examine what the construction explains and which parts might be useful elsewhere. Formal verification supports this work, while mathematical exposition makes the reasoning accessible to other people.'}
];
export function ProofProcess(){const [active,setActive]=useState(0);return <div className="proof-process"><div className="proof-steps" role="group" aria-label="Explore how a proof is checked">{stages.map((s,i)=><button onClick={()=>setActive(i)} aria-pressed={active===i} key={s.title}><span className="step-circle">{i<active?<Check size={16}/>:i+1}</span><span>{s.title}</span><ChevronDown size={15}/></button>)}</div><div className="proof-detail" aria-live="polite"><p>{stages[active].description}</p></div></div>;}
export function Equation(){const [term,setTerm]=useState(0);const terms=[
  {symbol:'∂u/∂t',label:'Local acceleration',text:'The change in velocity measured at a fixed point as time passes.'},
  {symbol:'(u · ∇)u',label:'Advective acceleration',text:'A moving parcel encounters different velocities along its path. This term describes that change and makes the equation nonlinear: the velocity field also transports itself.'},
  {symbol:'−∇p',label:'Pressure gradient',text:'A pressure difference accelerates fluid from higher toward lower pressure. In incompressible flow, pressure also enforces the constraint that fluid parcels preserve their volume.'},
  {symbol:'νΔu',label:'Viscous diffusion',text:'Viscosity transfers momentum between neighboring regions, smoothing velocity gradients and dissipating kinetic energy. The Euler equations omit this term.'},
  {symbol:'f',label:'External forcing',text:'An applied force per unit mass changes the fluid’s momentum. The breakdown formulation requires this force and all its derivatives to remain smooth.'}
];return <div className="equation-panel"><div className="equation" role="group" aria-label="Explore the terms of the Navier–Stokes equation">{terms.map((t,i)=><span key={t.symbol}>{i>0&&<span className="operator">{i===2?'=':'+'}</span>}<button aria-pressed={term===i} onClick={()=>setTerm(i)}>{t.symbol}</button></span>)}</div><div className="equation-explanation" aria-live="polite"><strong>{terms[term].label}.</strong> {terms[term].text}</div><p className="viz-note">Here u is velocity, p is pressure divided by the constant density, and ν is kinematic viscosity. The accompanying condition ∇ · u = 0 expresses incompressibility: fluid parcels preserve their volume as they move.</p></div>;}
