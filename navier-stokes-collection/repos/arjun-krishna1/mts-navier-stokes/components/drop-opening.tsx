'use client';
import {useEffect, useState} from 'react';

export default function DropOpening({onOpen}: {onOpen: () => void}) {
  const [intro, setIntro] = useState(true);
  const [fading, setFading] = useState(false);
  const [ready, setReady] = useState(false);
  useEffect(() => {
    if (window.matchMedia('(prefers-reduced-motion: reduce)').matches) { setIntro(false); return; }
    if (!ready) return;
    const fade = window.setTimeout(() => setFading(true), 2000);
    const finish = window.setTimeout(() => setIntro(false), 2600);
    return () => { window.clearTimeout(fade); window.clearTimeout(finish); };
  }, [ready]);
  useEffect(() => {
    // A failed or stalled image request must never prevent opening the drop.
    const fallback = window.setTimeout(() => setIntro(false), 8000);
    return () => window.clearTimeout(fallback);
  }, []);
  return <>
    {intro && <div className={`intro-screen${fading ? ' is-fading' : ''}`} aria-hidden="true">
      <div className="intro-media"><img src="/images/catmath.gif" alt="" fetchPriority="high" onLoad={() => setReady(true)} onError={() => setIntro(false)} /><div className="halftone-overlay" /></div>
    </div>}
    <section className="drop-opening" aria-label="Open the Navier–Stokes drop">
      <div className="opening-content">
        <h1 className="opening-title"><span>How AI Solved the</span><br /><span>Million-Dollar</span><br /><span>Navier–Stokes Problem</span></h1>
        <button className="open-the-drop" onClick={onOpen}>OPEN THE DROP</button>
      </div>
    </section>
  </>;
}
