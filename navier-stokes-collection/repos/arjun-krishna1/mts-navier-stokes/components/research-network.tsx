'use client';

const colors = ['#83d5d5','#c1a5ed','#eac778','#a4d494','#e29fbd','#9ebbef'];
const centers = [{x:115,y:82},{x:250,y:54},{x:390,y:82},{x:115,y:236},{x:250,y:264},{x:390,y:236}];

export default function ResearchNetwork({stage, paused}: {stage:number; paused:boolean}) {
  const nodes = centers.flatMap((center, group) => Array.from({length:12},(_,i) => {
    const angle = i * Math.PI * (3 - Math.sqrt(5)), radius = 8 + Math.sqrt(i) * 11;
    return {x:center.x + Math.cos(angle)*radius,y:center.y + Math.sin(angle)*radius,group,i};
  }));
  return <svg className={`research-network stage-${stage}${paused?' paused':''}`} viewBox="0 0 510 320" role="img" aria-label={[
    'Several teams explore different approaches independently.',
    'One smaller team develops the Euler result.',
    'Findings flow from the teams into shared notes, then back to the teams.',
    'The teams concentrate their work on a common Navier–Stokes argument.',
    'The argument passes to formal proof checking.'
  ][stage]}>
    <defs><radialGradient id="research-center"><stop stopColor="#94c7d6" stopOpacity=".16"/><stop offset="1" stopColor="#94c7d6" stopOpacity="0"/></radialGradient></defs>
    <circle cx="250" cy="159" r="108" fill="url(#research-center)"/>
    {centers.map((c,g)=><g key={g} className={`network-cluster cluster-${g}`} style={{opacity:stage===1&&g!==0?.18:1}}>
      {nodes.filter(n=>n.group===g).map(n=><g key={n.i}>
        <path d={`M${n.x},${n.y} L${c.x},${c.y}`} stroke={colors[g]} strokeOpacity=".18"/>
        <circle cx={n.x} cy={n.y} r={n.i%3===0?3:2} fill={colors[g]} opacity={n.i%3===0?1:.6}/>
      </g>)}
      <circle cx={c.x} cy={c.y} r="5" fill={colors[g]} className="network-node" style={{animationDelay:`${g*.3}s`}}/>
      <path d={`M${c.x},${c.y} Q${c.x},159 250,159`} fill="none" stroke={colors[g]} strokeOpacity={stage>=2?.3:.06}/>
      {stage>=2&&<path className="network-message" d={`M${c.x},${c.y} Q${c.x},159 250,159`} fill="none" pathLength="100" stroke={colors[g]} strokeWidth="2" strokeDasharray="3 97" style={{animationDelay:`${g*-.4}s`}}/>}
      {stage===2&&<path className="network-message network-return" d={`M${c.x},${c.y} Q${c.x},159 250,159`} fill="none" pathLength="100" stroke={colors[g]} strokeWidth="2" strokeDasharray="3 97" style={{animationDelay:`${g*-.65}s`}}/>}
    </g>)}
    <rect x="220" y="136" width="60" height="46" fill="#0a0d10" stroke={stage>=2?'#a8c0d3':'#4f5660'} />
    {stage===4?<path d="m238 159 8 8 17-19" stroke="#a4d494" strokeWidth="2" fill="none" className="network-check" pathLength="1"/>:<g stroke={stage>=2?'#a8c0d3':'#4f5660'} strokeWidth="1.3"><path d="M235 150h30 M235 157h22 M235 164h28 M235 171h16"/></g>}
    <text x="250" y="201" textAnchor="middle" className="network-label">{['SHARED QUESTION','EULER INSIGHT','SHARED NOTES','PROOF ARGUMENT','LEAN CHECKING'][stage]}</text>
  </svg>;
}
