import Projections.WordBudget

/-! Compare a near-maximizer with the estimate at half the weight.
This controls the charges of every small combination by O(e/t), replacing
the bound O(1/t) from nonnegativity alone. -/

noncomputable section
namespace Projections.Many.Start.Rate
open Polar SlopesFinite
attribute [local instance] State.finite

variable {P Q : Sample} {k D T : ℕ} {r : Fin k → ℚ} {s : ℚ} {t e : ℝ}

def Bound {k : ℕ} (r : Fin k → ℚ) (s : ℚ) (D : ℕ) (t e : ℝ) : Prop :=
  ∀ P : Sample, P.payoff s ≤ ((k:ℝ)*D) * ((1+10*e)*P.cost r D t)

def Prior {k : ℕ} (r : Fin k → ℚ) (s : ℚ) (D : ℕ) (t e : ℝ) : Prop :=
  1/20 ≤ e ∨ Bound r s D (t/2) (2*e)

private lemma half_gap (Q : Sample) (r : Fin k → ℚ) (D : ℕ) (ht : 0 < t) :
    t/2*(Q.C + Q.R 2) ≤ Q.cost r D t - Q.cost r D (t/2) := by
  have h : 0 ≤ ((t/2)/((k:ℝ)*D))*Q.joint := mul_nonneg (by positivity) Q.joint_pos
  unfold Sample.cost
  rw [show t/((k:ℝ)*D) = 2*((t/2)/((k:ℝ)*D)) by ring]
  linarith only [h]

private lemma lower_half {U V : ℝ} (he : 0 < e) (hu : 0 ≤ U)
    (h : (1-3*e)*U ≤ (1+10*(2*e))*V) : (1-23*e)*U ≤ V := by
  have h₁ : (1+10*(2*e))*(1-23*e) ≤ 1-3*e := by nlinarith only [sq_nonneg e]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+10*(2*e))
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₁ hu).trans h

structure Stable (P : Sample) (r : Fin k → ℚ) (s : ℚ) (D T : ℕ) (t e : ℝ)
    extends Setup P r D T t e where
  enough : ((k:ℝ)*D) * P.cost r D t ≤ P.payoff s
  prior : Prior r s D t e

namespace Stable

variable (z : Stable P r s D T t e)
include z

lemma charges (Q : Sample) (hu : Q.cost r D t ≤ (1+4*e)*P.cost r D t)
    (hp : ((k:ℝ)*D) * ((1-3*e)*P.cost r D t) ≤ Q.payoff s) :
    Q.C ≤ (64*e/t)*P.cost r D t ∧ Q.R 2 ≤ (64*e/t)*P.cost r D t := by
  have ht := z.tolerance
  have he := z.positive
  have hk := z.toSetup.size_pos
  have hd := z.degree
  have h : (1-23*e)*P.cost r D t ≤ Q.cost r D (t/2) := by
    rcases z.prior with h|h
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) z.pos.le)
        (Q.cost_nonneg _ _ (by positivity))
    · exact lower_half he z.pos.le (le_of_mul_le_mul_left (hp.trans (h Q)) (by positivity))
  have hb : Q.C + Q.R 2 ≤ (64*e/t)*P.cost r D t := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ht]
    linarith only [h,hu,half_gap Q r D ht,mul_pos he z.pos]
  exact ⟨(le_add_of_nonneg_right (Q.R_nonneg (by decide))).trans hb,
    (le_add_of_nonneg_left Q.C_nonneg).trans hb⟩

lemma original : P.C ≤ (64*e/t)*P.cost r D t := by
  have he := z.positive
  refine (z.charges P (le_mul_of_one_le_left z.pos.le ?_) ?_).1
  · linarith only [he]
  · refine le_trans ?_ z.enough
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left z.pos.le (by linarith only [he])) (by positivity)

lemma payoff_comb {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → ℚ) (i : ι)
    (hi : c i = 1) (h : (P.combination c).B.h - P.B.h ≤ e*((k:ℝ)*D)*P.cost r D t)
    (hu : (P.combination c).cost r D t ≤ (1+4*e)*P.cost r D t) :
    ((k:ℝ)*D)*((1-3*e)*P.cost r D t) ≤ (P.combination c).payoff s := by
  let Q := P.combination c
  have ht := z.tolerance
  have he := z.positive
  have hq : Q.cost r D t ≤ 2*P.cost r D t :=
    hu.trans (mul_le_mul_of_nonneg_right (by linarith only [z.small]) z.pos.le)
  have hj : Q.joint-P.joint ≤ 2*e*((k:ℝ)*D)*P.cost r D t + Q.C + P.C :=
    by linarith only [h,Q.J_to_B,P.B_to_J]
  have hj' : Q.joint-P.joint ≤ 6*e*((k:ℝ)*D)*P.cost r D t := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [mul_le_mul_of_nonneg_left hj ht.le,hq,(Q.controls r D ht).1,
      (P.controls r D ht).1,mul_le_mul_of_nonneg_right z.large z.pos.le,z.pos]
  have hx : P.target s 1 ≤ Q.target s 1 := by
    have h₀ := total_ge P.law (fun w => (1:ℚ) • P.X w+s • P.Y w) P.side c i hi
    rw [P.total_row] at h₀
    exact h₀
  have hp := z.enough
  change _ ≤ Q.payoff s
  unfold Sample.payoff Sample.M at hp ⊢
  linarith only [hp,hx,hj']

lemma batch {j n : ℕ} (hn : 0 < n) (hsize : k^j*n ≤ T)
    (h : P.growth r j n ≤ e*((k:ℝ)*D)*P.cost r D t) :
    (P.batch r j n).C ≤ (64*e/t)*P.cost r D t ∧
    (P.batch r j n).R 2 ≤ (64*e/t)*P.cost r D t ∧
    (P.batch r j n).avg r ≤ (1+4*e)*P.cost r D t := by
  let i : Slots k j n := (fun _ => z.unitIndex, ⟨0,hn⟩)
  have hi : weights r j n i = 1 := by simp [weights,i,word,z.letter]
  have hc := z.toSetup.small_cost (weights r j n) i hi (by rwa [slots_card]) h
  have hq := z.charges _ hc (z.payoff_comb _ i hi h hc)
  exact ⟨hq.1,hq.2,((P.batch r j n).avg_cost r D z.tolerance.le).trans hc⟩

end Stable
end Projections.Many.Start.Rate
