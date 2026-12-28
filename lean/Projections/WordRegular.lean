import Projections.WordSelect

/-! # The cost of every combination whose second marginal has grown little -/
noncomputable section
namespace Projections.Many
open SlopesFinite
attribute [local instance] State.finite

variable {k D T : ℕ} {r : Fin k → ℚ} {t e : ℝ}

namespace Sample

variable (P : Sample)
lemma A_le_B : P.A.h ≤ P.B.h + P.C := by
  unfold C
  linarith only [P.plus_A,P.joint_le]
lemma B_le_A : P.B.h ≤ P.A.h + P.C := by
  unfold C
  linarith only [P.plus_B,P.joint_le]
lemma B_to_J : 2*P.B.h ≤ P.joint + P.C := by
  unfold C
  linarith only [P.plus_B]
lemma J_to_B : P.joint ≤ 2*P.B.h + P.C := by
  linarith only [P.A_le_B,P.joint_le]

lemma controls (r : Fin k → ℚ) (D : ℕ) (ht : 0 < t) :
    t * P.C ≤ P.cost r D t ∧ t * P.R 2 ≤ P.cost r D t := by
  have h := P.charge_cost r D ht.le
  have h0 := mul_nonneg ht.le P.C_nonneg
  have h1 := mul_nonneg ht.le (P.R_nonneg (n:=2) (by decide))
  constructor <;> linarith only [h,h0,h1]

end Sample

private lemma small_change {U V K J A C : ℝ}
    (hp : 0 < U) (hv : 0 ≤ V) (hk : 0 < K) (ht : 0 < t)
    (he : 0 < e) (he' : e ≤ 1/4) (hbig : 1 ≤ e*K*t)
    (hdisc : 2*K*(V-(1+e)*U) ≤ J)
    (hraw : J ≤ 2*e*K*U + A + C)
    (ha : t*A ≤ V) (hc : t*C ≤ U) :
    V ≤ (1+4*e)*U := by
  have hc₁ : t*(2*K*(V-(1+e)*U)) ≤ t*(2*e*K*U + A + C) :=
    mul_le_mul_of_nonneg_left (hdisc.trans hraw) ht.le
  have hc₂ : V+U ≤ e*K*t*(V+U) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hbig (add_nonneg hv hp.le)
  have hh : (2-e)*V ≤ (2+5*e)*U := by
    apply le_of_mul_le_mul_left _ (mul_pos hk ht)
    linarith only [hc₁,hc₂,ha,hc]
  have h₀ : 0 < 2-e := by linarith only [he']
  apply le_of_mul_le_mul_left _ h₀
  have hr : 2+5*e ≤ (2-e)*(1+4*e) := by nlinarith only [he,he']
  exact hh.trans ((mul_le_mul_of_nonneg_right hr hp.le).trans_eq (mul_assoc _ _ _))

structure Setup (P : Sample) (r : Fin k → ℚ) (D T : ℕ) (t e : ℝ) extends
    Prepared P r D T t e where
  unitIndex : Fin k
  letter : r unitIndex = 1
  degree : 0 < D
  tolerance : 0 < t
  positive : 0 < e
  small : e ≤ 1/4
  large : 1 ≤ e*((k:ℝ)*D)*t

namespace Setup

variable {P : Sample} (z : Setup P r D T t e)
include z

lemma size_pos : 0 < k := Fin.pos z.unitIndex

lemma small_cost {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → ℚ) (i : ι)
    (hi : c i = 1) (hn : Fintype.card ι ≤ T)
    (h : (P.combination c).B.h - P.B.h ≤ e*((k:ℝ)*D)*P.cost r D t) :
    (P.combination c).cost r D t ≤ (1+4*e)*P.cost r D t := by
  let Q := P.combination c
  have ht := z.tolerance
  have hk := z.size_pos
  have hd := z.degree
  exact small_change z.pos (Q.cost_nonneg r D ht.le) (by positivity) ht z.positive z.small
    z.large (z.regular c i hi hn) (by linarith only [h,Q.J_to_B,P.B_to_J])
    (Q.controls r D ht).1 (P.controls r D ht).1

lemma small_charges (Q : Sample) (h : Q.cost r D t ≤ (1+4*e)*P.cost r D t) :
    Q.C ≤ (2/t)*P.cost r D t ∧ Q.R 2 ≤ (2/t)*P.cost r D t := by
  have ht := z.tolerance
  have h2 := mul_le_mul_of_nonneg_right (show 1+4*e ≤ 2 by linarith only [z.small]) z.pos.le
  have le (a : ℝ) (ha : t*a ≤ Q.cost r D t) : a ≤ (2/t)*P.cost r D t := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm a]
    exact ha.trans (h.trans h2)
  exact ⟨le _ (Q.controls _ _ ht).1,le _ (Q.controls _ _ ht).2⟩

lemma original : P.C ≤ (2/t)*P.cost r D t :=
  (z.small_charges P (le_mul_of_one_le_left z.pos.le
    (by linarith only [z.positive]))).1

end Setup
end Projections.Many
