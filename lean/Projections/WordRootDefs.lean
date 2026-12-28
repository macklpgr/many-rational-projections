import Mathlib.Data.Matrix.Mul

/-! # Unit signed terms representing the rows of a rational matrix -/
noncomputable section

namespace Projections.WordRoot

/-- In each row, assign an input coordinate and a signed word (or zero)
to every slot. Coordinates and words may repeat. -/
def Row {W H : Type} [Fintype H] [DecidableEq H] (wt : W → ℚ) (M : Matrix H H ℚ) (n : ℕ) : Prop :=
  ∀ i, ∃ (w : Fin n → W) (j : Fin n → H) (e : Fin n → ℚ),
    (∀ t, e t = 0 ∨ e t = 1 ∨ e t = -1) ∧
    ∀ k, M i k = ∑ t : Fin n, if j t = k then e t * wt (w t) else 0

end Projections.WordRoot
