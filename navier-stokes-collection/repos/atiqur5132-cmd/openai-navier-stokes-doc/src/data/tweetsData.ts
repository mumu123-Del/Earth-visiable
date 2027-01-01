import { TweetData } from '../types';

export const TWEETS_DATA: Record<string, TweetData> = {
  // 1. OpenAI Blog Header Card
  'openai-blog': {
    id: 'openai-blog',
    authorName: 'OpenAI Research',
    handle: 'OpenAI',
    avatarColor: '#10A37F',
    verified: true,
    verifiedType: 'gold',
    timestamp: 'Sep 8, 2026',
    text: 'A Solution to the Navier-Stokes Existence and Smoothness Problem. We present a 165-page proof of finite-time blowup in 3D incompressible fluids, fully formalized and verified in Lean.',
    highlightWords: ['finite-time blowup', '165-page proof', 'verified in Lean'],
    metrics: {
      replies: '4.8K',
      reposts: '32.1K',
      likes: '148.9K',
      views: '12.4M',
    },
    linkUrl: 'https://openai.com/index/navier-stokes-solution/',
    mediaBadge: 'RESEARCH PAPER · 165 PAGES · LEAN 4',
    mediaType: 'code',
  },

  // 2. OpenAI Announcement Tweet
  'openai-announcement': {
    id: '2097374640582668336',
    authorName: 'OpenAI',
    handle: 'OpenAI',
    avatarColor: '#10A37F',
    verified: true,
    verifiedType: 'gold',
    timestamp: '11:42 AM · Sep 8, 2026',
    text: 'Today we are sharing a proof of finite-time singularity formation for the 3D Navier-Stokes equations. Derived by an internal frontier reasoning system over 88 hours of coordinated agent search.',
    highlightWords: ['proof of finite-time singularity', '88 hours of coordinated agent search'],
    metrics: {
      replies: '5.2K',
      reposts: '41.2K',
      likes: '189.4K',
      views: '18.1M',
    },
    linkUrl: 'https://x.com/OpenAI/status/2097374640582668336',
    mediaBadge: 'MATHEMATICAL PROOF · MILLENNIUM PROBLEM',
  },

  // 3. Noam Brown Tweet (polynoamial)
  'polynoamial-swarm': {
    id: '2097375837670785447',
    authorName: 'Noam Brown',
    handle: 'polynoamial',
    avatarColor: '#3B82F6',
    verified: true,
    verifiedType: 'blue',
    timestamp: '11:46 AM · Sep 8, 2026',
    text: 'This was not one model generating a paper in one pass. We orchestrated a swarm of ~10,000 reasoning agents operating concurrently for 88 hours, exploring lemma graphs and synthesizing Lean formal proofs.',
    highlightWords: ['swarm of ~10,000 reasoning agents', 'operating concurrently for 88 hours', 'Lean formal proofs'],
    metrics: {
      replies: '1.4K',
      reposts: '9.8K',
      likes: '54.2K',
      views: '4.9M',
    },
    linkUrl: 'https://x.com/polynoamial/status/2097375837670785447',
    mediaBadge: '10,000 AGENTS · PARALLEL SEARCH',
    mediaType: 'diagram',
  },

  // 4. Haider Tweet - Timeline & Breakdown
  'haider-timeline': {
    id: '2097381955264283125',
    authorName: 'Haider',
    handle: 'haider1',
    avatarColor: '#8B5CF6',
    verified: true,
    verifiedType: 'blue',
    timestamp: '12:12 PM · Sep 8, 2026',
    text: 'The timeline here is wild. Tristan Buckmaster (NYU) & Levent Alpöge (Anthropic) were using Codex for their blowup paper. Rumors circulated last week. Suddenly OpenAI drops a 165-page proof in Lean.',
    highlightWords: ['Tristan Buckmaster', 'Levent Alpöge', 'Anthropic', 'using Codex'],
    metrics: {
      replies: '892',
      reposts: '5.6K',
      likes: '38.4K',
      views: '3.1M',
    },
    linkUrl: 'https://x.com/haider1/status/2097381955264283125',
    mediaBadge: 'DISPUTE TIMELINE · ACADEMIA VS AI LABS',
  },

  // 5. Pigeon Tweet - Lean Verification
  'pigeon-lean': {
    id: '2097375842837938180',
    authorName: 'pigeon',
    handle: 'pigeon__s',
    avatarColor: '#EC4899',
    verified: true,
    verifiedType: 'blue',
    timestamp: '11:47 AM · Sep 8, 2026',
    text: 'Having the Navier-Stokes blowup theorem completely formalized in Lean 4 is the real paradigm shift. Every single deduction rule, norm estimate, and Sobolev embedding is mechanically checked. No human referee hall-passes.',
    highlightWords: ['completely formalized in Lean 4', 'mechanically checked', 'No human referee hall-passes'],
    metrics: {
      replies: '412',
      reposts: '3.9K',
      likes: '29.1K',
      views: '2.4M',
    },
    linkUrl: 'https://x.com/pigeon__s/status/2097375842837938180',
    mediaBadge: 'LEAN 4 THEOREM PROVER · 0 UNCHECKED STEPS',
    mediaType: 'code',
  },

  // 6. Dan Driscoll Tweet
  'driscoll-impact': {
    id: '2097379820728725976',
    authorName: 'Dan Driscoll',
    handle: 'DanDr1s',
    avatarColor: '#06B6D4',
    verified: true,
    verifiedType: 'blue',
    timestamp: '12:04 PM · Sep 8, 2026',
    text: 'Whether or not the Bubeck/Buckmaster private session controversy resolves peacefully, what cannot be undone is this: an AI agent collective just performed non-trivial frontier mathematical invention.',
    highlightWords: ['AI agent collective', 'frontier mathematical invention'],
    metrics: {
      replies: '348',
      reposts: '2.7K',
      likes: '21.5K',
      views: '1.8M',
    },
    linkUrl: 'https://x.com/DanDr1s/status/2097379820728725976',
    mediaBadge: 'ANALYSIS · AUTONOMOUS DISCOVERY',
  },

  // 7. Sam Altman Tweet - Scientific Frontiers
  'sama-frontiers': {
    id: '2097385167002415140',
    authorName: 'Sam Altman',
    handle: 'sama',
    avatarColor: '#10B981',
    verified: true,
    verifiedType: 'blue',
    timestamp: '12:24 PM · Sep 8, 2026',
    text: 'We are finally entering the era where AI does not merely organize human knowledge, but expands the boundary of what humanity knows to be true.',
    highlightWords: ['expands the boundary of what humanity knows to be true'],
    metrics: {
      replies: '3.1K',
      reposts: '18.4K',
      likes: '112.6K',
      views: '9.4M',
    },
    linkUrl: 'https://x.com/sama/status/2097385167002415140',
    mediaBadge: 'FRONTIER HORIZON · OPENAI',
  },

  // 8. Sam Altman Tweet - Declining $1M Prize
  'sama-prize': {
    id: '2097380249910854023',
    authorName: 'Sam Altman',
    handle: 'sama',
    avatarColor: '#10B981',
    verified: true,
    verifiedType: 'blue',
    timestamp: '12:05 PM · Sep 8, 2026',
    text: 'To be clear: OpenAI will not be accepting or claiming the $1M Clay Mathematics Millennium Prize. That prize was intended for human mathematicians. All our code, proofs, and weights belong to open science.',
    highlightWords: ['will not be accepting or claiming the $1M Clay Mathematics Millennium Prize', 'belong to open science'],
    metrics: {
      replies: '4.2K',
      reposts: '24.9K',
      likes: '142.3K',
      views: '14.2M',
    },
    linkUrl: 'https://x.com/sama/status/2097380249910854023',
    mediaBadge: 'PRIZE DECLINED · $1,000,000 RENOUNCED',
  },

  // 9. Sam Altman Tweet - Defending Team Integrity
  'sama-integrity': {
    id: '2097380833388790253',
    authorName: 'Sam Altman',
    handle: 'sama',
    avatarColor: '#10B981',
    verified: true,
    verifiedType: 'blue',
    timestamp: '12:07 PM · Sep 8, 2026',
    text: 'Our team worked around the clock with complete ethical integrity. The model did not read user data, prompt logs, or private drafts. Sebastien and the team are publishing full communication transcripts.',
    highlightWords: ['complete ethical integrity', 'did not read user data, prompt logs, or private drafts'],
    metrics: {
      replies: '2.8K',
      reposts: '14.1K',
      likes: '88.5K',
      views: '8.2M',
    },
    linkUrl: 'https://x.com/sama/status/2097380833388790253',
    mediaBadge: 'STATEMENT · INDEPENDENT RESEARCH',
  },

  // 10. Matthew Berman Tweet - Community Reaction
  'matthew-berman': {
    id: '2097384421091680730',
    authorName: 'Matthew Berman',
    handle: 'MatthewBerman',
    avatarColor: '#F59E0B',
    verified: true,
    verifiedType: 'blue',
    timestamp: '12:21 PM · Sep 8, 2026',
    text: 'OpenAI just claimed to solve a Millennium Prize Problem with 10,000 AI agents working for 88 hours. But the drama with Anthropic and Tristan Buckmaster is already overshadowing the science. Video coming.',
    highlightWords: ['solve a Millennium Prize Problem', '10,000 AI agents', 'drama with Anthropic'],
    metrics: {
      replies: '640',
      reposts: '4.3K',
      likes: '34.8K',
      views: '2.7M',
    },
    linkUrl: 'https://x.com/MatthewBerman/status/2097384421091680730',
    mediaBadge: 'AI COMMUNITY REACTION · FORWARD FUTURE',
  },

  // 11. Alex Getman Tweet - AGI & Future of Science
  'alex-getman': {
    id: '2097383018616742193',
    authorName: 'Alex Getman',
    handle: 'alexgetmancom',
    avatarColor: '#6366F1',
    verified: true,
    verifiedType: 'blue',
    timestamp: '12:16 PM · Sep 8, 2026',
    text: 'This changes the timeline for AGI in scientific discovery. 10k agents finding a mathematical counterexample in 88 hours that stumped humans for 180 years means brute-force reasoning scaling is alive and well.',
    highlightWords: ['changes the timeline for AGI', 'stumped humans for 180 years', 'reasoning scaling'],
    metrics: {
      replies: '512',
      reposts: '3.6K',
      likes: '27.4K',
      views: '2.1M',
    },
    linkUrl: 'https://x.com/alexgetmancom/status/2097383018616742193',
    mediaBadge: 'AGI ROADMAP · REASONING SCALING',
  },

  // 12. Haider Earlier Leak / Backstory Tweet
  'haider-early-leak': {
    id: '2097325631935840629',
    authorName: 'Haider',
    handle: 'haider1',
    avatarColor: '#8B5CF6',
    verified: true,
    verifiedType: 'blue',
    timestamp: '8:28 AM · Sep 8, 2026',
    text: 'Rumors flying that Anthropic and OpenAI are locked in a massive intellectual property dispute over a solved Millennium Prize problem. Apparently texts and NDAs were exchanged over the weekend.',
    highlightWords: ['locked in a massive intellectual property dispute', 'solved Millennium Prize problem'],
    metrics: {
      replies: '1.1K',
      reposts: '7.2K',
      likes: '46.9K',
      views: '4.2M',
    },
    linkUrl: 'https://x.com/haider1/status/2097325631935840629',
    mediaBadge: 'BREAKING NEWS · INITIAL LEAK',
  },
};
