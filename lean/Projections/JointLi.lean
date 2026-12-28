import Projections.JointProjection
import Projections.Bridge

namespace Projections.Joint
open Finset Slopes.Projections Slopes.Information
open scoped Classical

/-- The actual rational sum-difference exponent, for any positive
    number of extra input slopes and any representing complexity. -/
theorem strong_gap {R : List ℚ} {s : ℚ} {D : ℕ} (hk : 1 ≤ R.length) (hd : 0 < D)
    (hq : QuotientAt R s D) :
    1/(5+24*((R.length:ℝ)+1)*D) ≤ 2 - Slopes.Total.SD R s := by
  have h := (A_left_of_rep hk (dirs R) (has_dirs R) R.get
    ((mem_dirs R 0).mpr (Or.inl rfl)) ((mem_dirs R 1).mpr (Or.inr (Or.inl rfl)))
    (mem_insert_self ..) (fun i => (mem_dirs R _).mpr (Or.inr (Or.inr (List.get_mem R i))))
    s (Bridge.representsAt hd hq)).2
  rw [Bridge.card_exponents, (least_real R s).1.csInf_eq] at h
  exact h

end Projections.Joint
