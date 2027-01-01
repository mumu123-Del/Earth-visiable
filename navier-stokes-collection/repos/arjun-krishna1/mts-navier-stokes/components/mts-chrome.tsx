'use client';
import {useEffect,useRef,useState} from 'react';
import {referenceSponsors} from '@/lib/sponsors';
import {Menu,X,Sun,Moon,Globe,ArrowUpRight,Pause,Play} from 'lucide-react';
const xPath='M18.244 2.25h3.308l-7.227 8.26 8.502 11.24H16.17l-5.214-6.817L4.99 21.75H1.68l7.73-8.835L1.254 2.25H8.08l4.713 6.231zm-1.161 17.52h1.833L7.084 4.126H5.117z';
const discordPath='M20.317 4.369a19.79 19.79 0 0 0-4.885-1.515.074.074 0 0 0-.079.037c-.21.375-.444.864-.608 1.25a18.27 18.27 0 0 0-5.487 0 12.64 12.64 0 0 0-.617-1.25.077.077 0 0 0-.079-.037A19.736 19.736 0 0 0 3.677 4.37a.07.07 0 0 0-.032.027C.533 9.046-.32 13.58.099 18.057a.082.082 0 0 0 .031.057 19.9 19.9 0 0 0 5.993 3.03.078.078 0 0 0 .084-.028 14.09 14.09 0 0 0 1.226-1.994.076.076 0 0 0-.041-.106 13.107 13.107 0 0 1-1.872-.892.077.077 0 0 1-.008-.128c.126-.094.252-.192.372-.291a.074.074 0 0 1 .077-.01c3.928 1.793 8.18 1.793 12.061 0a.074.074 0 0 1 .078.009c.12.099.246.198.373.292a.077.077 0 0 1-.006.127 12.3 12.3 0 0 1-1.873.892.077.077 0 0 0-.041.107c.36.698.772 1.362 1.225 1.993a.076.076 0 0 0 .084.028 19.84 19.84 0 0 0 6.002-3.03.077.077 0 0 0 .032-.054c.5-5.177-.838-9.674-3.548-13.66a.061.061 0 0 0-.031-.03zM8.02 15.331c-1.183 0-2.157-1.085-2.157-2.419 0-1.333.956-2.419 2.157-2.419 1.21 0 2.176 1.096 2.157 2.42 0 1.333-.956 2.418-2.157 2.418zm7.975 0c-1.183 0-2.157-1.085-2.157-2.419 0-1.333.955-2.419 2.157-2.419 1.21 0 2.176 1.096 2.157 2.42 0 1.333-.946 2.418-2.157 2.418z';
export function MtsHeader({reading,paused,setPaused,technical,light,setTechnical,setLight,onCover,onChapter,chapterLabels}:{reading:boolean;paused:boolean;setPaused:(v:boolean)=>void;technical:boolean;light:boolean;setTechnical:(v:boolean)=>void;setLight:(v:boolean)=>void;onCover:()=>void;onChapter:(i:number)=>void;chapterLabels:string[]}){
  const [open,setOpen]=useState(false);const dialog=useRef<HTMLDialogElement>(null);const trigger=useRef<HTMLButtonElement>(null);
  useEffect(()=>{if(open)dialog.current?.showModal();else dialog.current?.close();},[open]);
  const close=()=>{setOpen(false);trigger.current?.focus();};
  return <><header className={`mts-topbar${reading ? ' is-reading' : ''}`}>
    <button ref={trigger} className="mts-menu" aria-label="Open drops menu" onClick={()=>setOpen(true)}><Menu size={18} strokeWidth={2.2}/></button>
    <a className="mts-brand" href="https://drops.mts.now/" aria-label="Home"><img src="/mts-mark.svg" alt="" width="60" height="26"/><span>MTS</span></a>
    <nav className="mts-primary" aria-label="Primary"><a className="mts-nav-link active" href="https://drops.mts.now/">DROPS</a><a className="mts-nav-link" href="https://www.mts.now/" target="_blank" rel="noreferrer">MTS</a><button className={`mts-nontech ${!technical?'is-on':''}`} aria-pressed={!technical} onClick={()=>setTechnical(!technical)}>NON-TECHNICAL MODE</button></nav>
    <div className="mts-topbar-right"><nav className="mts-socials" aria-label="MTS social links"><a className="mts-social social-x" href="https://x.com/mtslive" target="_blank" rel="noreferrer" aria-label="Follow @mtslive on X"><svg width="14" height="14" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path d={xPath}/></svg></a><a className="mts-social social-discord" href="https://discord.gg/mtslive" target="_blank" rel="noreferrer" aria-label="Join the MTS Discord"><svg width="15" height="15" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path d={discordPath}/></svg></a><a className="mts-social social-globe" href="https://www.mts.now/" target="_blank" rel="noreferrer" aria-label="MTS main site"><Globe size={15}/></a></nav><button className="mts-theme" aria-label={light?'Switch to dark theme':'Switch to light theme'} onClick={()=>setLight(!light)}>{light?<Moon size={14}/>:<Sun size={14}/>}</button></div>
  </header>
  <dialog ref={dialog} className="mts-drawer" onCancel={close} onClick={e=>{if(e.target===dialog.current){const r=dialog.current.getBoundingClientRect();if(e.clientX<r.left||e.clientX>r.right)close();}}}><div className="drawer-heading"><span>MTS / DROPS</span><button className="icon-button" aria-label="Close drops menu" onClick={close}><X size={18}/></button></div><button className="drawer-cover" onClick={()=>{close();onCover();}}><span className="eyebrow">THE LATEST DROP</span><strong>How AI Solved the Million-Dollar Navier–Stokes Problem</strong></button><nav aria-label="Chapters">{chapterLabels.map((label,i)=><button key={label} onClick={()=>{close();onChapter(i);}}><span>{String(i+1).padStart(2,'0')}</span>{label}<ArrowUpRight size={14}/></button>)}</nav><a className="drawer-earlier" href="https://drops.mts.now/aimath/">How AI Started Proving Theorems <ArrowUpRight size={16}/></a><button className="drawer-motion" onClick={()=>setPaused(!paused)}>{paused?<Play size={15}/>:<Pause size={15}/>} {paused?'Play background motion':'Pause background motion'}</button><a className="drawer-all" href="https://drops.mts.now/">EXPLORE ALL DROPS ↗</a></dialog></>;
}
export function MtsFooter({paused}: {paused: boolean}) {
  return <>
    <aside className={`sponsors-bar${paused ? ' is-paused' : ''}`} aria-label="Sponsor strip from the original MTS drop">
      <div className="sponsors-bar-inner"><span className="sponsors-eyebrow">SPONSORED BY</span>
        <div className="sponsors-bar-viewport"><div className="sponsors-bar-track">
          {Array.from({length: 5}, (_, repeat) => referenceSponsors.map(sponsor => <a
            className="sponsor-tile" key={`${repeat}-${sponsor.name}`} href={sponsor.url}
            target="_blank" rel="noreferrer" aria-label={sponsor.name}
            aria-hidden={repeat > 0 || undefined} tabIndex={repeat > 0 ? -1 : undefined}>
            <img src={sponsor.image} alt={sponsor.name} loading="lazy" />
          </a>))}
        </div></div>
      </div>
    </aside>
    <footer className="mts-site-foot"><span>DROPS.MTS.NOW</span><span><a href="https://www.mts.now/">MTS.NOW</a><span className="footer-dot">·</span><a href="https://x.com/mtslive">@MTSLIVE</a></span></footer>
  </>;
}
