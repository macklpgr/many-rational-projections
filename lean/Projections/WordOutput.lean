import Projections.WordOutputRows

/-! # From commuting roots to the original output entropy

The two observations X+Y′ and sY−Y′ determine X+sY and retain the
independent sample Y′ when the original pair is known. The remaining
difference entropy is bounded using the commuting roots on an array.
-/

noncomputable section
namespace Projections.Many.Sample
open SlopesFinite SlopesFinite.State ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
open Polar WordOutput
attribute [local instance] State.finite

/-- Matrix dimension cancels. Every slot receives l independent masks.
Only q has to be nonzero. -/
theorem word_output_at (P : Sample) {k m L v : ℕ} (r : Fin k → ℚ)
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {p q s : ℚ} (hq : q ≠ 0) (he : p = q*s) (hv : 0 < v)
    (A B : Matrix J J ℚ) (hc : Commute A B)
    (ha : A ^ v = p • (1 : Matrix J J ℚ))
    (hb : B ^ v = q • (1 : Matrix J J ℚ))
    (ra : WordRoot.Row (word (m:=m) r) A L) (rb : WordRoot.Row (word (m:=m) r) B L)
    (l : ℕ) :
    P.payoff s ≤ P.C/2 + (v:ℝ)*(P.block r m ((2*L)*l) - P.B.h +
      ((2*L:ℕ):ℝ)*(P.g (l+1) - P.g l)) := by
  let D := P.block r m ((2*L)*l) - P.B.h + ((2*L:ℕ):ℝ)*(P.g (l+1) - P.g l)
  let U := cube P J
  have hb' := inj_of_pow (G:=P.V) hv hq hb
  have h₁ : WordOutput.dist U (act A) (act B) ≤ (Fintype.card J:ℝ)*D :=
    row_cost P r A B ra rb l
  have hJ : 0 < (Fintype.card J:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  change P.payoff s ≤ P.C/2 + (v:ℝ)*D
  by_cases hp : p = 0
  · have hs := (mul_eq_zero.mp (he.symm.trans hp)).resolve_left hq
    have h₂ : 0 ≤ D := nonneg_of_mul_nonneg_right
      ((dist_nonneg U (act A) (act B) hb').trans h₁) hJ
    have h₃ : P.target s 1 = P.A.h := by
      rw [hs]
      simp only [target,one_smul,zero_smul,add_zero]
      rfl
    rw [payoff,h₃,C,M]
    linarith only [P.plus_A,mul_nonneg (Nat.cast_nonneg (α:=ℝ) v) h₂]
  · have ha' := inj_of_pow (G:=P.V) hv hp ha
    have h₂ := (dist_pow U A B hc ha' hb' hv).trans
      (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg v))
    rw [ha,hb,scalar_distance P J hq he,mul_left_comm (v:ℝ)] at h₂
    have h₃ := le_of_mul_le_mul_left h₂ hJ
    have h₄ := P.decouple s 1
    simp only [one_smul] at h₄
    change P.target s 1 + P.B.h ≤ (plus P.A P.B).h +
      H P.twinLaw (twinDiff P s) P.twinSide at h₄
    rw [payoff,C,M]
    linarith only [h₃,h₄]

/-- Universal mask length L₀² and full multiplicity L₀³ with L₀=2L. -/
theorem word_output (P : Sample) {k m L v : ℕ} (r : Fin k → ℚ)
    {H : Type} [Fintype H] [DecidableEq H] [Nonempty H]
    {p q s : ℚ} (hq : q ≠ 0) (he : p = q*s) (hv : 0 < v)
    (A B : Matrix H H ℚ) (hc : Commute A B)
    (ha : A ^ v = p • (1 : Matrix H H ℚ))
    (hb : B ^ v = q • (1 : Matrix H H ℚ))
    (ra : WordRoot.Row (word (m:=m) r) A L) (rb : WordRoot.Row (word (m:=m) r) B L) :
    P.payoff s ≤ P.C/2 + (v:ℝ)*(P.block r m ((2*L)*((2*L)^2)) - P.B.h +
      ((2*L:ℕ):ℝ)*(P.g ((2*L)^2+1) - P.g ((2*L)^2))) :=
  P.word_output_at r hq he hv A B hc ha hb ra rb ((2*L)^2)

end Projections.Many.Sample
