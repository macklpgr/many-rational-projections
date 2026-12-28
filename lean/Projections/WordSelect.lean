import Projections.WordFee

/-! # Selecting one law regular for all finite combinations up to a chosen size -/
noncomputable section
namespace Projections.Many
open Polar SlopesFinite ReuseEntropy
attribute [local instance] State.finite

variable {k D T : ℕ} {s : ℚ} {r : Fin k → ℚ} {t β e : ℝ}

namespace Sample
variable (P : Sample)

lemma joint_pos : 0 ≤ P.joint := Recover.H_nonnegative _ _ _

lemma avg_cost (r : Fin k → ℚ) (D : ℕ) (ht : 0 ≤ t) :
    P.avg r ≤ P.cost r D t :=
  le_trans (le_add_of_nonneg_right
    (mul_nonneg ht (add_nonneg P.C_nonneg (P.R_nonneg (n:=2) (by decide)))))
    (le_add_of_nonneg_right (mul_nonneg (by positivity) P.joint_pos))

lemma charge_cost (r : Fin k → ℚ) (D : ℕ) (ht : 0 ≤ t) :
    t*(P.C+P.R 2) ≤ P.cost r D t :=
  le_trans (le_add_of_nonneg_left (P.avg_nonneg r))
    (le_add_of_nonneg_right (mul_nonneg (by positivity) P.joint_pos))

lemma joint_cost (r : Fin k → ℚ) (D : ℕ) (ht : 0 ≤ t) :
    t/((k:ℝ)*D) * P.joint ≤ P.cost r D t :=
  le_add_of_nonneg_left (add_nonneg (P.avg_nonneg r)
    (mul_nonneg ht (add_nonneg P.C_nonneg (P.R_nonneg (by decide)))))

lemma cost_nonneg (r : Fin k → ℚ) (D : ℕ) (ht : 0 ≤ t) : 0 ≤ P.cost r D t :=
  (P.avg_nonneg r).trans (P.avg_cost r D ht)

lemma capped (r : Fin k → ℚ) (s : ℚ) (hk : 0 < k) (hd : 0 < D) (ht : 0 < t) :
    P.payoff s ≤ ((k:ℝ)*D/t) * P.cost r D t := by
  have h := mul_le_mul_of_nonneg_left (P.joint_cost r D ht.le)
    (by positivity : 0 ≤ (k:ℝ)*D/t)
  rw [← mul_assoc,div_mul_div_cancel₀ ht.ne',div_self (by positivity),one_mul] at h
  unfold payoff M
  linarith only [h,P.target_le_joint s,P.joint_pos]

end Sample

/-- The coefficient list need only contain one occurrence of the unit. -/
structure Prepared (P : Sample) (r : Fin k → ℚ) (D T : ℕ) (t e : ℝ) : Prop where
  pos : 0 < P.cost r D t
  regular : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → ℚ) (i : ι),
    c i = 1 → Fintype.card ι ≤ T →
      2*((k:ℝ)*D)*((P.combination c).cost r D t - (1+e)*P.cost r D t) ≤
        (P.combination c).joint - P.joint

private lemma selected {K T n R U L F V G : ℝ} (hK : 1 ≤ K) (hR : K ≤ R)
    (hn : 1 ≤ n) (hn' : n ≤ T) (hu : 0 < U)
    (he : 0 < e) (hclose : (R-e/T)*U < L)
    (hf : F + V ≤ n*U) (hv : (n-1)*L-G/2 ≤ R*V) (hg : 0 ≤ G) :
    2*K*(F-(1+e)*U) ≤ G := by
  have hp : 0 < R := by linarith only [hR,hK]
  have ht : 0 < T := by linarith only [hn,hn']
  have hc : (n-1)*(R*U-L) ≤ e*U := by
    have h : R*U-L ≤ (e/T)*U := by linarith only [hclose]
    refine (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hn)).trans ?_
    have h' : n-1 ≤ T := by linarith only [hn']
    exact (mul_le_mul_of_nonneg_right h' (by positivity)).trans_eq
      (by rw [← mul_assoc,mul_div_cancel₀ _ ht.ne'])
  have h₁ := mul_le_mul_of_nonneg_left hf hp.le
  have h₂ := mul_le_mul_of_nonneg_right (hK.trans hR) (mul_pos he hu).le
  by_cases h : 0 ≤ F-(1+e)*U
  · linarith only [h₁,h₂,hv,hc,mul_le_mul_of_nonneg_right hR h]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos
      (by linarith only [hK]) (le_of_not_ge h)) hg

theorem prepare (hk : 0 < k) (hd : 0 < D) (hT : 0 < T)
    (ht : 0 < t) (he : 0 < e) (hb : 0 < β) (hb' : β < 1)
    (hx : ∃ P : Sample, 0 < P.cost r D t ∧ (k:ℝ)*D * P.cost r D t < β*P.payoff s) :
    ∃ P : Sample, Prepared P r D T t e ∧ (k:ℝ)*D * P.cost r D t < β*P.payoff s := by
  let K := (k:ℝ)*D
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (by exact_mod_cast hd)
  let W := {x : ℝ | ∃ P : Sample, 0 < P.cost r D t ∧ x = P.payoff s / P.cost r D t}
  have hW : BddAbove W := by
    refine ⟨K/t,?_⟩
    rintro _ ⟨P,hp,rfl⟩
    exact (div_le_iff₀ hp).mpr (P.capped r s hk hd ht)
  let R := sSup W
  have hfull (P : Sample) : P.payoff s ≤ R * P.cost r D t := by
    rcases (P.cost_nonneg r D ht.le).eq_or_lt with h|h
    · have h₀ := P.capped r s hk hd ht
      rw [← h,mul_zero] at h₀ ⊢
      exact h₀
    exact (div_le_iff₀ h).mp (le_csSup hW ⟨P,h,rfl⟩)
  obtain ⟨Q,hq,hQ⟩ := hx
  have hR : K/β < R := by
    apply (lt_div_iff₀ hq).mpr _ |>.trans_le
      (show Q.payoff s / Q.cost r D t ≤ R from le_csSup hW ⟨Q,hq,rfl⟩)
    rw [div_mul_eq_mul_div,div_lt_iff₀ hb,mul_comm _ β]
    exact hQ
  have hr : K ≤ R := (show K ≤ K/β from (le_div_iff₀ hb).mpr (by nlinarith only [hK,hb'])).trans hR.le
  have hw : W.Nonempty := ⟨_,Q,hq,rfl⟩
  have ht' : max (K/β) (R-e/T) < R := max_lt hR (sub_lt_self _ (by positivity))
  obtain ⟨_,⟨P,hp,rfl⟩,hP⟩ := exists_lt_of_lt_csSup hw ht'
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hP
  refine ⟨P,⟨hp,?_⟩,?_⟩
  · intro ι _ _ c i hi hn
    have h0 : (1:ℝ) ≤ Fintype.card ι :=
      by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩)
    exact selected hK hr h0 (by exact_mod_cast hn : (Fintype.card ι:ℝ) ≤ T) hp he
      ((lt_div_iff₀ hp).mp h₂) (P.cost_split c r ht.le)
      ((P.rem_payoff c hi s).trans (hfull _)) (sub_nonneg.mpr (P.sum_joint_ge c hi))
  · have h := (lt_div_iff₀ hp).mp h₁
    rw [div_mul_eq_mul_div,div_lt_iff₀ hb,mul_comm _ β] at h
    exact h

end Projections.Many
