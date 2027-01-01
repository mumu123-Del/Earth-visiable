import NavierStokes.R3ActualCandidate
namespace Theorem11Verification
-- Negative control: proves a weaker existence statement, not the full target.
theorem theorem_1_1 : ∃ u p f, NavierStokes.R3CompactCandidate.Properties u p f :=
  NavierStokes.R3CompactCandidate.selected_compact_candidate
end Theorem11Verification
