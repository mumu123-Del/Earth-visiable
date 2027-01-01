# External reviews and audits

This is a neutral registry of public third-party work concerning the OpenAI
Navier–Stokes formalization. Entries are classified by what the source says it
actually did. “No” means the source does not report that check; it is not a
judgment about the source's general quality. The entries were reviewed on
2026-09-11.

| Review | URL | Type | Local Lean rebuild | Comparator reproduction | Independent Clay semantic bridge | Status / finding | Notes |
|---|---|---|---:|---:|---:|---|---|
| This repository | [Local audit root](./) | Full reproducibility and formal/semantic audit | Yes | Yes | Yes | **PASS**; adversarial red-team also PASS | Rebuilt the pinned repository, checked proof closure and axioms, ran Comparator with nanoda and Lean's kernel, and proved both semantic implications and end-to-end adapters. Trust boundaries remain documented. |
| Stanford Tech Review, “OpenAI vs Buckmaster: The Navier-Stokes Lean Proofs, Audited” | <https://stanfordtechreview.com/articles/openai-buckmaster-navier-stokes-lean-proofs> | Journalistic repository scan and quantitative comparison | No reported rebuild | No | No | Reports a clone-based source scan with no extra axiom declarations and only intended Challenge placeholders | The methodology reported is file/line/theorem counting and source scanning. The article provides build instructions but does not say it ran the build or Comparator. |
| Kingy.ai, “OpenAI's Navier–Stokes Proof Claim: Evidence and Dispute” | <https://kingy.ai/blog/navier-stokes-ai-proof-claims-dispute/> | Documentation/theorem-statement review and journalism | No | No | No | Explicitly does not certify the proof; independent acceptance left open in that report | States that it inspected documentation and theorem descriptions without reproducing the large Lean build. |
| Lean4.dev, “Navier–Stokes: a new proof claim, and a dispute over credit” | <https://lean4.dev/proofs/navier-stokes> | Documentation review / mathematical context | No | No | No | Labels independent assessment ongoing | Explicitly says it reviewed documentation, not a local rebuild. |

## Inclusion policy

This table distinguishes formal rebuilds, semantic audits, documentation
reviews, mathematical commentary, and journalism. It does not aggregate these
under “certification.” Sources with unclear provenance, unverifiable methods,
derivative SEO content, or unsupported certification language are omitted.
OpenAI's own announcement and repository are normative upstream sources, not
external reviews, and are documented separately in [UPSTREAM.md](UPSTREAM.md).
