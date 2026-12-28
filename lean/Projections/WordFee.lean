import Projections.WordSplit

/-! # The full cost has nonnegative loss under any weighted sum split -/
noncomputable section
namespace Projections.Many
open Polar SlopesFinite ReuseEntropy ReuseEntropy.IndependentBlocks
attribute [local instance] State.finite

variable {ι A G S L : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
  [AddCommGroup G] [Module ℚ G]

private def columnSwap (ι A : Type) : ((ι → A) × (ι → A)) ≃ (ι → A × A) where
  toFun w i := (w.1 i,w.2 i)
  invFun w := (fun i => (w i).1,fun i => (w i).2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Module ℚ G] in
lemma column_entropy (p : Law A) (s : A → S) (x y : A → G) :
    H (prod (copiesLaw ι p) (copiesLaw ι p))
      (fun w => vec ι x w.1 + vec ι y w.2) (split (vec ι s) (vec ι s)) =
      Fintype.card ι * H (prod p p) (fun w => x w.1 + y w.2) (split s s) := by
  rw [← vec_entropy]
  apply H_congr _ _ (columnSwap ι A)
  · intro w
    exact (Finset.prod_mul_distrib (s:=Finset.univ)
      (f:=fun i => p.wt (w.1 i)) (g:=fun i => p.wt (w.2 i))).symm
  · intro u v
    simp only [vec,split,funext_iff,Prod.mk.injEq,Function.comp_apply,forall_and]
    rfl
  · exact fun _ _ _ => Iff.rfl

lemma sum_two (p : Law A) (s : A → S) (x y : A → G) (c : ι → ℚ) (z : (ι → A) → L)
    (hx : ∀ i j, z i = z j → total c x i = total c x j)
    (hy : ∀ i j, z i = z j → total c y i = total c y j) :
    H (prod (copiesLaw ι p) (copiesLaw ι p))
      (fun w => total c x w.1 + total c y w.2) (split (vec ι s) (vec ι s)) +
    H (prod (copiesLaw ι p) (copiesLaw ι p)) (fun w => vec ι x w.1 + vec ι y w.2)
      (split (pair (vec ι s) z) (pair (vec ι s) z)) ≤
    Fintype.card ι * H (prod p p) (fun w => x w.1 + y w.2) (split s s) := by
  rw [← column_entropy]
  let P := prod (copiesLaw ι p) (copiesLaw ι p)
  let k := split (vec ι s) (vec ι s)
  let Z := split z z
  let a : (ι → A) × (ι → A) → ι → G := fun w => vec ι x w.1 + vec ι y w.2
  let b : (ι → A) × (ι → A) → G := fun w => total c x w.1 + total c y w.2
  have h : H P a (split (pair (vec ι s) z) (pair (vec ι s) z)) = H P a (pair k Z) := by
    apply H_side
    intro v w
    simp only [pair,split,Prod.mk.injEq,k,Z]
    tauto
  rw [h]
  apply Recover.decoder P a a b Z k
  · intro i j _ e
    have he (w) : b w = ∑ l, c l • a w l := by
      simp only [a,b,total,Pi.add_apply,vec,Function.comp_apply,smul_add,Finset.sum_add_distrib]
    rw [he,he,e]
  · intro i j _ e
    exact congrArg₂ (· + ·) (hx _ _ (Prod.mk.inj e).1) (hy _ _ (Prod.mk.inj e).2)
  · exact fun _ _ _ _ e => e

omit [Module ℚ G] in
lemma double_h (U : State G) : (copies U 2).h = (plus U U).h :=
  (State.h_Iso (comp (plusCongr (copiesOne U) (refl U)) (copiesSucc U 1))).symm

namespace Sample

variable (P : Sample) (c : ι → ℚ)

lemma sum_C : (P.combination c).C + (P.remainder c).C ≤ Fintype.card ι * P.C := by
  have h : (plus (P.combination c).A (P.combination c).B).h +
      (plus (P.remainder c).A (P.remainder c).B).h ≤ Fintype.card ι * (plus P.A P.B).h :=
    sum_two P.law P.side P.X P.Y c (pair (total c P.X) (total c P.Y))
      (fun _ _ e => (Prod.mk.inj e).1) (fun _ _ e => (Prod.mk.inj e).2)
  unfold C
  linarith only [h,P.sum_joint c]

lemma sum_R : (P.combination c).R 2 + (P.remainder c).R 2 ≤ Fintype.card ι * P.R 2 := by
  have ha : (plus (P.combination c).A (P.combination c).A).h +
      (plus (P.remainder c).A (P.remainder c).A).h ≤ Fintype.card ι * (plus P.A P.A).h :=
    sum_two P.law P.side P.X P.X c (pair (total c P.X) (total c P.Y))
      (fun _ _ e => (Prod.mk.inj e).1) (fun _ _ e => (Prod.mk.inj e).1)
  have hb : (plus (P.combination c).B (P.combination c).B).h +
      (plus (P.remainder c).B (P.remainder c).B).h ≤ Fintype.card ι * (plus P.B P.B).h :=
    sum_two P.law P.side P.Y P.Y c (pair (total c P.X) (total c P.Y))
      (fun _ _ e => (Prod.mk.inj e).2) (fun _ _ e => (Prod.mk.inj e).2)
  simp only [R,double_h]
  linarith only [ha,hb,P.sum_joint c]

lemma cost_split {k D : ℕ} (r : Fin k → ℚ) {t : ℝ} (ht : 0 ≤ t) :
    (P.combination c).cost r D t + (P.remainder c).cost r D t ≤
    Fintype.card ι * P.cost r D t := by
  unfold cost
  have h := mul_le_mul_of_nonneg_left (add_le_add (P.sum_C c) (P.sum_R c)) ht
  have hj := congrArg (t/((k:ℝ)*D) * ·) (P.sum_joint c)
  linarith only [P.sum_avg c r,h,hj]

end Sample
end Projections.Many
