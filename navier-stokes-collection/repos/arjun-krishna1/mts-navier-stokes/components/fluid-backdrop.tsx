'use client';
import {useEffect, useRef} from 'react';

// The reference's two radial waves, dot spacing, hue field, opacity and phase speed.
// An artistic overture, not a fluid simulation.
export default function FluidBackdrop({paused, light}: {paused: boolean; light: boolean}) {
  const canvas = useRef<HTMLCanvasElement>(null);
  const config = useRef({paused, light});
  const redraw = useRef(() => {});
  useEffect(() => { config.current = {paused, light}; redraw.current(); }, [paused, light]);
  useEffect(() => {
    const el = canvas.current, ctx = el?.getContext('2d');
    if (!el || !ctx) return;
    let width = 0, height = 0, frame = 0, phase = 0, last = 0, dirty = true;
    const reduced = window.matchMedia('(prefers-reduced-motion: reduce)');
    redraw.current = () => { dirty = true; };
    const resize = () => {
      const dpr = Math.min(window.devicePixelRatio || 1, 2);
      width = window.innerWidth; height = window.innerHeight;
      el.width = Math.floor(width * dpr); el.height = Math.floor(height * dpr);
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0); dirty = true;
    };
    const draw = (now: number) => {
      frame = requestAnimationFrame(draw);
      if (document.hidden) { last = 0; return; }
      const frozen = config.current.paused || reduced.matches;
      if (frozen && !dirty) { last = 0; return; }
      // Original 0.012 per frame at 60 Hz, independent of display refresh rate.
      if (!frozen) phase += last ? Math.min(now - last, 32) * .00072 : .012;
      last = now; dirty = false;
      ctx.clearRect(0, 0, width, height);
      const step = width < 600 ? 14 : 18, cx = width / 2, cy = height / 2;
      for (let y = 0; y <= height + step; y += step) for (let x = 0; x <= width + step; x += step) {
        const primary = Math.sin(.012 * Math.hypot(x - cx, y - cy) - 1.4 * phase);
        const secondary = Math.sin(.018 * Math.hypot(x - cx - 220 * Math.cos(.3 * phase), y - cy - 180 * Math.sin(.25 * phase)) + phase);
        const radius = ((primary + secondary) * .25 + .5) * step * .46;
        if (radius <= .4) continue;
        ctx.fillStyle = `hsla(${((x + y) * .35 + 28 * phase) % 360},55%,${config.current.light ? 48 : 64}%,.82)`;
        ctx.beginPath(); ctx.arc(x, y, radius, 0, 2 * Math.PI); ctx.fill();
      }
    };
    resize(); frame = requestAnimationFrame(draw);
    window.addEventListener('resize', resize); reduced.addEventListener('change', resize);
    return () => { cancelAnimationFrame(frame); window.removeEventListener('resize', resize); reduced.removeEventListener('change', resize); };
  }, []);
  return <canvas ref={canvas} className="fluid-backdrop" aria-hidden="true" />;
}
