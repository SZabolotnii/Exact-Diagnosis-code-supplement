import Mathlib.Tactic

/-!
# Example file

Replace with the paper's algebra. Keep every declaration inside the
`Supplement` namespace: the axiom audit only looks there.
-/

namespace Supplement

theorem sq_nonneg' (x : ℝ) : 0 ≤ x ^ 2 := sq_nonneg x

end Supplement
