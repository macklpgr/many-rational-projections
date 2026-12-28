import Projections.WordSum

/-! # The effect of splitting on the joint entropy, target and input charges -/
noncomputable section
namespace Projections.Many.Sample
open Polar SlopesFinite ReuseEntropy ReuseEntropy.IndependentBlocks

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (P : Sample) (c : ι → ℚ)

lemma sum_joint :
    (P.combination c).joint + (P.remainder c).joint =
      Fintype.card ι * P.joint := by
  let x := pair P.X P.Y
  have h : H (copiesLaw ι P.law) (pair (total c x) (vec ι x)) (vec ι P.side) =
      Fintype.card ι * P.joint := by
    refine Eq.trans ?_ (vec_entropy P.law x P.side)
    apply H_recode
    intro u v _
    exact ⟨fun e => (Prod.mk.inj e).2,fun e => Prod.ext (total_dep c x e) e⟩
  unfold x at h
  rw [H_chain,total_pair,H_recode _ (vec ι (pair P.X P.Y))
    (pair (vec ι P.X) (vec ι P.Y)) _ (by
      intro u v _
      simp only [vec_pair,pair,Prod.mk.injEq])] at h
  exact h

lemma sum_joint_ge {i : ι} (hi : c i = 1) :
    P.joint ≤ (P.combination c).joint := by
  have h := total_ge P.law (pair P.X P.Y) P.side c i hi
  rw [total_pair] at h
  exact h

lemma sum_B :
    (P.combination c).B.h + (P.remainder c).B.h ≤ Fintype.card ι * P.B.h :=
  total_split P.law P.Y P.side c (pair (total c P.X) (total c P.Y))
    fun _ _ h => (Prod.mk.inj h).2

omit [DecidableEq ι] in
lemma total_row (r : ℚ) :
    total c (fun w => (1:ℚ) • P.X w + r • P.Y w) =
    fun w => (1:ℚ) • total c P.X w + r • total c P.Y w := by
  funext w
  simp only [total,one_smul,smul_add,Finset.sum_add_distrib,Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

lemma sum_target (s : ℚ) :
    (P.combination c).target s 1 + (P.remainder c).target s 1 ≤
      Fintype.card ι * P.target s 1 := by
  let u := fun w => (1:ℚ) • P.X w + s • P.Y w
  have h := total_split P.law u P.side c (pair (total c P.X) (total c P.Y)) (by
    intro a b e
    unfold u
    rw [P.total_row]
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    simp only [h₁,h₂])
  unfold u at h
  rw [P.total_row] at h
  exact h

lemma sum_avg {k : ℕ} (r : Fin k → ℚ) :
    (P.combination c).avg r + (P.remainder c).avg r ≤ Fintype.card ι * P.avg r := by
  unfold avg
  rw [← add_div,← mul_div_assoc,← Finset.sum_add_distrib,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  unfold D
  linarith only [P.sum_B c,P.sum_joint c,P.sum_target c (r i)]

lemma target_le_joint (s : ℚ) : P.target s 1 ≤ P.joint := by
  let u := fun w => (1:ℚ) • P.X w + s • P.Y w
  have e : H P.law (pair u (pair P.X P.Y)) P.side = P.joint := by
    apply H_recode
    intro i j _
    refine ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext ?_ h⟩
    exact congrArg (fun z : P.V × P.V => (1:ℚ) • z.1 + s • z.2) h
  rw [H_chain] at e
  exact le_trans (le_add_of_nonneg_right (Recover.H_nonnegative _ _ _)) e.le

lemma rem_target {i : ι} (hi : c i = 1) (s : ℚ) :
    ((Fintype.card ι:ℝ)-1) * P.target s 1 -
      ((P.combination c).joint - P.joint) ≤ (P.remainder c).target s 1 := by
  let u := fun w => (1:ℚ) • P.X w + s • P.Y w
  let x := pair P.X P.Y
  let h := vec ι P.side
  let q := copiesLaw ι P.law
  have e : H P.law (pair u x) P.side = P.joint := by
    apply H_recode
    intro j l _
    exact ⟨fun e => (Prod.mk.inj e).2,fun e => Prod.ext
      (congrArg (fun z : P.V × P.V => (1:ℚ) • z.1 + s • z.2) e) e⟩
  rw [H_chain] at e
  change P.target s 1 + H P.law x (pair P.side u) = P.joint at e
  have z := total_ge P.law x (pair P.side u) c i hi
  have ez : H q (total c x) (vec ι (pair P.side u)) =
      H q (total c x) (pair h (vec ι u)) := by
    apply H_side
    intro v w
    rw [vec_pair]
    simp only [h,pair,Prod.mk.injEq]
  rw [ez] at z
  have he : H q (pair (vec ι u) (total c x)) h =
      H q (pair (total c x) (vec ι u)) h := by
    apply H_recode
    intro a b _
    simp only [pair,Prod.mk.injEq,and_comm]
  rw [H_chain,H_chain q (total c x)] at he
  have hv : H q (vec ι u) h = (Fintype.card ι:ℝ) * P.target s 1 := vec_entropy _ u _
  have hc : H q (total c x) h = (P.combination c).joint := by
    unfold x
    rw [total_pair]
    rfl
  have hr : H q (vec ι u) (pair h (total c x)) = (P.remainder c).target s 1 := by
    unfold x
    rw [total_pair]
    rfl
  rw [hv,hc,hr] at he
  linarith only [he,z,e]

lemma rem_payoff {i : ι} (hi : c i = 1) (s : ℚ) :
    ((Fintype.card ι:ℝ)-1) * P.payoff s -
      ((P.combination c).joint - P.joint)/2 ≤ (P.remainder c).payoff s := by
  unfold payoff M
  linarith only [P.rem_target c hi s,P.sum_joint c]

end Projections.Many.Sample
