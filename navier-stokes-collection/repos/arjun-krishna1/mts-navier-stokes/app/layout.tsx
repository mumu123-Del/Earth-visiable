import type { Metadata } from 'next';
import './globals.css';
export const metadata: Metadata = {
  title: 'How AI Solved the Million-Dollar Navier–Stokes Problem — MTS',
  description: 'An interactive account of the Navier–Stokes problem, the vortex behind OpenAI’s proof, and the AI system that found it.',
  openGraph: { title: 'How AI Solved the Million-Dollar Navier–Stokes Problem', description: 'An interactive account of the Navier–Stokes problem, the vortex behind OpenAI’s proof, and the AI system that found it.', type: 'article' },
  twitter: { card: 'summary', title: 'How AI Solved the Million-Dollar Navier–Stokes Problem — MTS', description: 'An interactive account of the Navier–Stokes problem, the vortex behind OpenAI’s proof, and the AI system that found it.' }
};
export default function RootLayout({ children }: Readonly<{children: React.ReactNode}>) { return <html lang="en"><body>{children}</body></html>; }
