# Red-team Comparator rerun provenance

Working checkout: `audit-comparator/`

- checkout HEAD: `8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`
- checkout source origin: local clone of `audit-openai/`; the latter has origin
  `https://github.com/openai/NavierStokesAndEuler.git`
- source worktree: clean before the run
- Comparator command: `lake exe comparator ComparatorChallenges/NavierStokes.json`
- `COMPARATOR_NANODA`:
  `/home/fra/NavierStokesMillennium/audit-artifacts/nanoda-src/target/release/nanoda_bin`
- `COMPARATOR_LANDRUN`:
  `/home/fra/NavierStokesMillennium/audit-artifacts/landrun`
- nanoda binary SHA-256:
  `4882c99d05ecae39e2b57568c9e3b8edf42c102067a93f6c4178911eedd5e9de`
- landrun binary SHA-256:
  `37853e85ddebf3f72435b9eb0b9dbd3463e170e206af6c16c29d435165b9af98`
- transcript: `redteam-comparator-rerun.log`
- exit code: `redteam-comparator-rerun.exit` (`0`)

The command used absolute overrides rather than relying on `PATH`. The rerun
replayed already-built Lake targets; it did not claim to be a from-zero rebuild.
It did independently repeat both exports, nanoda checking, Lean default-kernel
checking, and Comparator's statement comparison.
