'use client';
import {useCallback,useEffect,useRef,useState} from 'react';
import {ArrowUpRight,X} from 'lucide-react';
import FlowLab from './flow-lab';
import FluidBackdrop from './fluid-backdrop';
import DropOpening from './drop-opening';
import {MtsHeader,MtsFooter} from './mts-chrome';
import {Equation,ProofProcess} from './visuals';
import {VortexExplorer,AgentResearch,ResearchContext} from './discovery-visuals';
import {sources} from '@/lib/sources';
const chapters=[
  {slug:'the-drop',label:'Cover',title:'How AI Solved the Million-Dollar Navier–Stokes Problem'},
  {slug:'the-question',label:'The $1M question',title:'The Million-Dollar Question'},
  {slug:'the-results',label:'Inside the vortex',title:'How the Flow Breaks Down'},
  {slug:'the-ai',label:'How AI found it',title:'How the AI Search Worked'},
  {slug:'the-timeline',label:'Checking the proof',title:'From a Written Argument to a Formal Proof'},
  {slug:'the-dispute',label:'The Euler results',title:'The Concurrent Work on Euler'},
  {slug:'what-next',label:'What changes now',title:'What the Result Changes'},
  {slug:'sources',label:'References',title:'References'}
];
function Technical({children,enabled}:{children:React.ReactNode;enabled:boolean}) {return enabled?<>{children}</>:null;}

export default function Drop(){
  const [chapter,setChapter]=useState(0),[technical,setTechnical]=useState(true),[light,setLight]=useState(false),[menu,setMenu]=useState(false);
  const [opened,setOpened]=useState(false),[paused,setPaused]=useState(false),[flipping,setFlipping]=useState(false);
  const turnTimer=useRef<ReturnType<typeof setTimeout>|null>(null);
  const touchStart=useRef<{x:number;y:number}|null>(null);
  const titleRef=useRef<HTMLHeadingElement>(null);
  const go=useCallback((index:number)=>{
    if(index<0||index>=chapters.length)return;
    if(turnTimer.current)clearTimeout(turnTimer.current);
    setMenu(false);
    const change=()=>{setChapter(index);setOpened(true);setFlipping(false);window.history.replaceState(null,'',`#${chapters[index].slug}`);window.scrollTo({top:0,behavior:'instant'});requestAnimationFrame(()=>titleRef.current?.focus({preventScroll:true}));};
    if(opened&&index!==chapter&&!window.matchMedia('(prefers-reduced-motion: reduce)').matches){setFlipping(true);turnTimer.current=setTimeout(change,320);}else change();
  },[opened,chapter]);
  const showCover=useCallback(()=>{if(turnTimer.current)clearTimeout(turnTimer.current);setOpened(false);setFlipping(false);setMenu(false);window.history.replaceState(null,'',window.location.pathname);window.scrollTo({top:0,behavior:'instant'});},[]);
  useEffect(()=>()=>{if(turnTimer.current)clearTimeout(turnTimer.current);},[]);
  useEffect(()=>{
    if(window.matchMedia('(prefers-reduced-motion: reduce)').matches)setPaused(true);
    const readHash=()=>{const hash=window.location.hash.slice(1);const slug=hash==='the-flow'?'the-question':hash;const i=chapters.findIndex(x=>x.slug===slug);if(i>=0){setChapter(i);setOpened(true);if(slug!==hash)window.history.replaceState(null,'',`#${slug}`);}};readHash();
    try{setLight(localStorage.getItem('mts-ns-theme')==='light');setTechnical(localStorage.getItem('mts-ns-technical')!=='false');}catch{}
    window.addEventListener('hashchange',readHash);return ()=>window.removeEventListener('hashchange',readHash);
  },[]);
  useEffect(()=>{document.documentElement.dataset.theme=light?'light':'dark';try{localStorage.setItem('mts-ns-theme',light?'light':'dark');}catch{}},[light]);
  useEffect(()=>{try{localStorage.setItem('mts-ns-technical',String(technical));}catch{}},[technical]);
  useEffect(()=>{const handler=(e:KeyboardEvent)=>{if(e.key==='Escape'){setMenu(false);return;}const target=e.target as HTMLElement;if(target.closest('input,button,a,summary,select,textarea,[role="dialog"]')||e.altKey||e.metaKey||e.ctrlKey)return;if(!opened)return;if(e.key==='ArrowRight'){e.preventDefault();go(chapter+1);}if(e.key==='ArrowLeft'){e.preventDefault();go(chapter-1);}};window.addEventListener('keydown',handler);return ()=>window.removeEventListener('keydown',handler);},[chapter,go,opened]);
  const chapterNav=(bottom=false)=><nav className={`chapter-nav ${bottom?'bottom-nav':''}`} aria-label={bottom?'Continue the drop':'Chapter navigation'}><button onClick={()=>go(chapter-1)} disabled={chapter===0||flipping} aria-label="Previous chapter">BACK</button><button className="chapter-current" aria-expanded={menu} aria-controls="chapter-menu" onClick={()=>{setMenu(!menu);if(bottom)window.scrollTo({top:0,behavior:'smooth'});}}><span>{chapter+1} / {chapters.length}</span><span>{chapters[chapter].label}</span></button><button disabled={flipping} onClick={()=>chapter===chapters.length-1?showCover():go(chapter+1)}>{chapter===chapters.length-1?'BACK TO COVER':'CONTINUE'}</button><span className="reader-swipe-hint">‹ &nbsp; SWIPE TO TURN PAGES &nbsp; ›</span></nav>;
  return <div className="mts-shell">
    <a className="skip-link" href="#main">Skip to the drop</a>
    <FluidBackdrop paused={paused} light={light}/>
    <MtsHeader reading={opened} paused={paused} setPaused={setPaused} technical={technical} light={light} setTechnical={setTechnical} setLight={setLight} onCover={showCover} onChapter={go} chapterLabels={chapters.map(c=>c.label)}/>
    {!opened?<main id="main" className="opening-main"><DropOpening onOpen={()=>go(0)}/></main>:<main id="main" className={`drop-shell ${chapter===0?'cover-shell':''} ${flipping?'is-flipping':''}`}>
      {chapterNav()}
      {menu&&<div className="chapter-menu" id="chapter-menu"><div className="menu-heading"><span>INSIDE THIS DROP</span><button aria-label="Close chapters" className="icon-button" onClick={()=>setMenu(false)}><X size={18}/></button></div>{chapters.map((c,i)=><button key={c.slug} onClick={()=>go(i)} aria-current={chapter===i?'step':undefined}><span>{String(i+1).padStart(2,'0')}</span>{c.label}{chapter===i?<span className="you-are-here">YOU ARE HERE</span>:<ArrowUpRight size={15}/>}</button>)}</div>}
      <article className={`article chapter-${chapter}`} key={chapter} onTouchStart={e=>{if((e.target as HTMLElement).closest('button,a,input,summary,.flow-lab,svg'))return;const t=e.touches[0];touchStart.current={x:t.clientX,y:t.clientY};}} onTouchCancel={()=>{touchStart.current=null;}} onTouchEnd={e=>{const t=touchStart.current;touchStart.current=null;if(!t)return;const end=e.changedTouches[0],dx=end.clientX-t.x,dy=end.clientY-t.y;if(Math.abs(dx)>70&&Math.abs(dx)>Math.abs(dy)*1.5)go(chapter+(dx<0?1:-1));}}>
        <div className="article-heading"><h1 ref={titleRef} tabIndex={-1}>{chapters[chapter].title}</h1>{chapter===0&&<div className="article-meta"><span>DROP 67 by MTS | TECH</span><time dateTime="2026-09-08">09.08.26</time></div>}</div>
        {chapters[chapter].slug==='the-drop'&&<>
          <FlowLab compact light={light}/>
          <p className="lede cover-lede">In 1934, Jean Leray established the existence of generalized solutions to the equations of three-dimensional fluid motion. Whether a flow that begins smooth must remain smooth was left unresolved. In 2000, the Clay Mathematics Institute made the question one of its seven Millennium Prize Problems.</p>
          <p>On September 8, 2026, OpenAI announced a proof that an initially stationary fluid can develop unbounded velocity in finite time under a smooth external force. The construction retains viscosity and keeps the total kinetic energy finite.</p>
          <p>The search combined parallel attempts, code execution, and findings passed between groups of agents. An earlier result for the Euler equations redirected the effort toward Navier–Stokes, and the resulting argument was then formalized in Lean.</p>
        </>}
        {chapters[chapter].slug==='the-question'&&<>
          <p className="lede">The Navier–Stokes equations apply Newton’s laws to a fluid. Pressure and external forces accelerate it, moving fluid carries momentum with it, and viscosity smooths out differences in velocity.</p>
          <p>The mathematical question is whether a flow that begins smooth must remain smooth. A failure would mean velocities growing beyond every finite bound as a particular time approaches. This is called a finite-time singularity.</p>
          <Technical enabled={technical}><Equation/></Technical>
          <p>OpenAI’s construction begins with fluid at rest and applies a smooth force. The speed becomes unbounded while total energy stays finite. This addresses the breakdown formulations C and D of the Millennium Prize problem, which allow smooth external forcing.</p>
        </>}
        {chapters[chapter].slug==='the-results'&&<>
          <p className="lede">The construction concentrates motion in a shrinking vortex. Fluid spirals toward its axis and leaves along it in opposite directions. As the core narrows, its rotation intensifies.</p>
          <VortexExplorer technical={technical}/>
          <p>High speed can coexist with finite energy when it occupies a sufficiently small volume. Doubling the speed multiplies kinetic energy by four; reducing the moving volume to one quarter offsets that increase.</p>
          <p>The difficult part is keeping the external force smooth. The proof adds oscillations around the core whose momentum transport cancels an otherwise unbounded imbalance in the equations. The singularity develops in the fluid’s motion while the applied force remains regular.</p>
        </>}
        {chapters[chapter].slug==='the-ai'&&<>
          <p className="lede">OpenAI began the search on September 1 as an evaluation of an internal model across several open mathematical problems. Agents could run code, consult a cached internet, and exchange messages within their groups.</p>
          <h2>Searching Different Formulations</h2>
          <p>Separate groups received versions A and B, which ask for global smoothness, and C and D, which ask for breakdown. These assignments gave the search distinct objectives: derive estimates that keep a flow regular, or construct one that becomes singular.</p>
          <p>An agent’s work could extend beyond producing an argument in prose. Code execution allows a calculation to be tested and its output returned to the reasoning process. Group communication lets another agent use an intermediate result without repeating the work that produced it.</p>
          <h2>The Euler Result Redirected the Search</h2>
          <p>Nearly 100 agents found an unforced Euler blowup argument after about 50 hours. Researchers then moved resources from other problems to Navier–Stokes and supplied the Euler result to those agents. A newer model checkpoint was introduced during the effort.</p>
          <AgentResearch/>
          <h2>Passing Findings Between Groups</h2>
          <p>Codex consolidated useful intermediate findings into follow-up prompts for other groups. The successful group was guided this way. This gave later attempts access to mathematical work developed elsewhere in the search, while groups continued to investigate different approaches.</p>
          <p>The announced process therefore included decisions about which questions to pursue, when to redirect resources, and which findings to pass on. Those decisions shaped what the agents could build on. The next stage was to turn the resulting argument into a proof that could be checked in Lean.</p>
        </>}
        {chapters[chapter].slug==='the-timeline'&&<>
          <p className="lede">A written proof explains why a conclusion follows from its assumptions. A formal proof encodes those assumptions and deductions in a language whose rules a computer can check.</p>
          <p>In Lean, a theorem is represented as a type and its proof as a term of that type. Automated tactics help construct the term; a small checking kernel verifies it. The kernel checks the completed proof independently of the model that produced it.</p>
          <ProofProcess/>
          <p>The correspondence between the formal statement and the intended theorem still requires attention. A successful check establishes the encoded conclusion from its declared assumptions. Readers must examine those assumptions and understand how the formal definitions express the original problem.</p>
          <p>OpenAI released both a written argument and a Lean repository. The two formats support different kinds of examination: one develops the mathematical construction in prose, while the other makes its formal statements and deductions available for checking.</p>
          <div className="proof-links"><a href={sources.find(s=>s.id==='paper')!.url} target="_blank" rel="noreferrer">READ THE PAPER <ArrowUpRight size={16}/></a><a href={sources.find(s=>s.id==='formal')!.url} target="_blank" rel="noreferrer">EXPLORE THE LEAN CODE <ArrowUpRight size={16}/></a></div>
        </>}
        {chapters[chapter].slug==='the-dispute'&&<>
          <p className="lede">The Euler equations describe incompressible flow without viscosity. Removing the viscous term eliminates one of the mechanisms that resists the concentration of motion, so a blowup result for Euler does not automatically establish one for Navier–Stokes.</p>
          <p>Levent Alpöge and Tristan Buckmaster developed a result for Euler with a smooth external force. OpenAI’s Euler construction instead starts from smooth initial motion and applies no external force. Its Navier–Stokes result restores viscosity and uses smooth forcing.</p>
          <ResearchContext/>
          <p>The role of forcing is part of each theorem. A force can supply momentum throughout the evolution; in the unforced problem, singular behavior must develop from the initial motion. The distinction determines which constructions are available and which estimates a proof must satisfy.</p>
          <p>Buckmaster’s statement and OpenAI’s announcement also give differing accounts of credit and the possible role of training data. Both are included in the references, alongside the papers, so the mathematical results and the researchers’ accounts can be read together.</p>
        </>}
        {chapters[chapter].slug==='what-next'&&<>
          <p className="lede">A finite-time singularity identifies a limit of the smooth continuum description of a fluid. Real water consists of molecules; at sufficiently small scales, its behavior requires a physical description that accounts for that structure.</p>
          <p>The construction gives mathematicians a specific mechanism to study: concentration of motion that persists despite viscosity, with a force that remains regular. It establishes a breakdown example under the allowed forcing conditions. The question of smoothness for arbitrary unforced three-dimensional Navier–Stokes flow remains separate.</p>
          <p>For scientific computing, the result raises questions about how numerical methods behave near strongly concentrating flows. It does not by itself establish a new forecasting method or show how often such behavior occurs in physical systems.</p>
          <p>For AI research, a useful next test is whether the same organization of search, shared results, and formal checking succeeds on other problems. Repeated results would help distinguish a broadly useful research method from success on one particular construction.</p>
          <p>OpenAI says it will not seek the million-dollar prize. Clay’s award process requires publication in a qualifying outlet, at least two years after publication, and general acceptance in the mathematical community before a solution can be considered.</p>
          <figure className="fluid-cat-outro"><div><img src="/images/catmath.gif" alt="The MTS math-cat animation" loading="lazy"/><span className="intro-halftone"/></div></figure>
        </>}
        {chapters[chapter].slug==='sources'&&<>
          <div className="sources-list">{sources.map((s,i)=><a key={s.id} href={s.url} target="_blank" rel="noreferrer"><span className="source-number">{String(i+1).padStart(2,'0')}</span><div><h3>{s.label} <ArrowUpRight size={18}/></h3><p>{s.type}. {s.note}</p></div></a>)}</div>
          <p className="production-note">The flow animation runs on a two-dimensional grid. The vortex shows schematic trajectories, and the agent diagram illustrates how findings move between groups. These figures explain the ideas rather than reproduce the research calculations or a recorded agent run.</p>
          <p className="production-note">This independent recreation uses the original MTS drop’s branding, cat animation, and sponsor strip as an interface reference. It does not imply those sponsors support this edition.</p>
          <a className="previous-drop" href="https://drops.mts.now/aimath/"><h3>How AI Started Proving Theorems <ArrowUpRight size={22}/></h3></a>
        </>}
      </article>
      {chapterNav(true)}
    </main>}
    <MtsFooter paused={paused}/>
  </div>;
}
