'use client';
import {useEffect, useRef} from 'react';

type Props = {concentration: number; playing: boolean};

// A schematic trajectory field. It illustrates inward spiral and axial outflow;
// it is not a numerical solution of the published construction.
export default function VortexCanvas({concentration, playing}: Props) {
  const ref = useRef<HTMLCanvasElement>(null);
  const settings = useRef({concentration, playing});
  useEffect(() => { settings.current = {concentration, playing}; }, [concentration, playing]);

  useEffect(() => {
    const canvas = ref.current, ctx = canvas?.getContext('2d');
    if (!canvas || !ctx) return;
    const motion = matchMedia('(prefers-reduced-motion: reduce)');
    let frame = 0, time = 0, last = 0, visible = true, phase = settings.current.concentration / 100;
    let previousPhase = -1, needsDraw = true;
    const resize = new ResizeObserver(() => {
      const ratio = Math.min(devicePixelRatio || 1, 2);
      const width = canvas.getBoundingClientRect().width;
      canvas.width = Math.round(width * ratio); canvas.height = Math.round(width * 420 / 700 * ratio);
      ctx.setTransform(canvas.width / 700, 0, 0, canvas.width / 700, 0, 0);
      needsDraw = true;
    });
    const intersection = new IntersectionObserver(([entry]) => { visible = entry.isIntersecting; });
    resize.observe(canvas); intersection.observe(canvas);
    function point(s: number, strand: number, p: number) {
      const radius = 120 * Math.pow(.22, p) * (1 - .73 * s);
      const angle = strand * Math.PI / 8 + s * Math.PI * 5;
      const z = (strand < 16 ? -1 : 1) * 145 * Math.pow(.65, p) * Math.pow(s, 1.28);
      const x = Math.cos(angle) * radius, depth = Math.sin(angle) * radius;
      return {x: 350 + x * .992 + z * .126, y: 205 + z * .992 - x * .126 + depth * .25, depth, radius};
    }
    function draw(now: number) {
      frame = requestAnimationFrame(draw);
      if (!visible || document.hidden) { last = 0; return; }
      const elapsed = last ? Math.min(now - last, 40) / 1000 : 0;
      last = now;
      const target = settings.current.concentration / 100;
      phase = motion.matches ? target : phase + (target - phase) * (1 - Math.exp(-elapsed * 12));
      const running = settings.current.playing && !motion.matches;
      if (!running && Math.abs(phase - previousPhase) < .0001 && !needsDraw) return;
      if (running) time += elapsed * (.19 + phase * .45);
      previousPhase = phase; needsDraw = false;
      ctx!.fillStyle = '#080b10'; ctx!.fillRect(0, 0, 700, 420);
      for (let y = 25; y < 405; y += 20) for (let x = 30; x < 680; x += 20) {
        ctx!.fillStyle = 'rgba(151,172,182,.11)'; ctx!.beginPath(); ctx!.arc(x, y, .6, 0, Math.PI * 2); ctx!.fill();
      }
      const halo = ctx!.createRadialGradient(350, 205, 5, 350, 205, 210);
      halo.addColorStop(0, 'rgba(120,151,192,.085)'); halo.addColorStop(1, 'rgba(120,151,192,0)');
      ctx!.fillStyle = halo; ctx!.fillRect(120, 0, 460, 420);
      ctx!.strokeStyle = 'rgba(181,190,210,.2)'; ctx!.lineWidth = 1; ctx!.setLineDash([3, 6]);
      ctx!.beginPath(); ctx!.ellipse(350, 205, 124, 157, -.125, 0, Math.PI * 2); ctx!.stroke();
      ctx!.beginPath(); ctx!.moveTo(328, 34); ctx!.lineTo(372, 376); ctx!.stroke(); ctx!.setLineDash([]);
      for (let strand = 0; strand < 32; strand++) {
        for (let j = 0; j < 66; j++) {
          const s = j / 66, a = point(s, strand, phase), b = point((j + 1) / 66, strand, phase);
          const alpha = .12 + (a.depth / Math.max(1, a.radius) + 1) * .2;
          ctx!.strokeStyle = `hsla(${178 - s * 142},66%,${61 + s * 9}%,${alpha})`;
          ctx!.lineWidth = strand % 4 === 0 ? 1.45 : .8;
          ctx!.beginPath(); ctx!.moveTo(a.x, a.y); ctx!.lineTo(b.x, b.y); ctx!.stroke();
        }
        for (let tracer = 0; tracer < 3; tracer++) {
          const s = (time + strand * .137 + tracer / 3) % 1;
          const a = point(s, strand, phase), tail = point(Math.max(0, s - .038), strand, phase);
          ctx!.strokeStyle = `hsla(${178 - s * 142},80%,77%,.86)`;
          ctx!.lineWidth = 1.8; ctx!.beginPath(); ctx!.moveTo(tail.x, tail.y); ctx!.lineTo(a.x, a.y); ctx!.stroke();
          ctx!.fillStyle = ctx!.strokeStyle; ctx!.beginPath(); ctx!.arc(a.x, a.y, 1.75, 0, Math.PI * 2); ctx!.fill();
        }
      }
      const arrow = (x: number, y: number, endX: number, endY: number) => {
        const a = Math.atan2(endY - y, endX - x);
        ctx!.strokeStyle = '#91c5c6'; ctx!.fillStyle = '#91c5c6'; ctx!.lineWidth = 1;
        ctx!.beginPath(); ctx!.moveTo(x, y); ctx!.lineTo(endX, endY); ctx!.stroke();
        ctx!.beginPath(); ctx!.moveTo(endX, endY); ctx!.lineTo(endX - 7 * Math.cos(a - .4), endY - 7 * Math.sin(a - .4));
        ctx!.lineTo(endX - 7 * Math.cos(a + .4), endY - 7 * Math.sin(a + .4)); ctx!.closePath(); ctx!.fill();
      };
      const r = 120 * Math.pow(.22, phase), h = 145 * Math.pow(.65, phase);
      arrow(135, 205, 350 - r - 14, 205); arrow(565, 205, 350 + r + 14, 205);
      arrow(350 - h * .126, 205 - h - 4, 345 - h * .126, 169 - h);
      arrow(350 + h * .126, 205 + h + 4, 355 + h * .126, 241 + h);
    }
    frame = requestAnimationFrame(draw);
    return () => { cancelAnimationFrame(frame); resize.disconnect(); intersection.disconnect(); };
  }, []);

  return <canvas ref={ref} className="vortex-canvas" role="img" aria-label="A three-dimensional schematic vortex. Tracers spiral inward and leave along the central axis. The slider shrinks the core and speeds up the tracers." />;
}
