import Projections.WordIndex

/-! # One application of the full input list

Observe each input on its own independent pair, and observe the sum of
the first coordinates once. These observations determine the required
combination. Given all second coordinates they retain the first ones.
-/
noncomputable section
namespace Projections.Many.Sample
open Polar SlopesFinite ReuseEntropy ReuseEntropy.IndependentBlocks
attribute [local instance] State.finite

variable (P : Sample) {k : ℕ} (r : Fin k → ℚ)

lemma recover_list :
    (P.combination r).B.h + (k:ℝ)*(P.joint - P.B.h) ≤
      (copies P.A k).h + ∑ i, P.target (r i) 1 := by
  let p := copiesLaw (Fin k) P.law
  let s := vec (Fin k) P.side
  let x := vec (Fin k) P.X
  let y := vec (Fin k) P.Y
  let u := fun (w : Fin k → P.Ω) (i : Fin k) => (1:ℚ) • P.X (w i) + r i • P.Y (w i)
  let a := Limit.total P.X k
  let b := total r P.Y
  have hx : H p x (pair s y) = (k:ℝ)*(P.joint - P.B.h) := by
    have hj : H p (pair y x) s = (k:ℝ)*P.joint := by
      have h := vec_entropy (ι:=Fin k) P.law (pair P.X P.Y) P.side
      rw [Fintype.card_fin] at h
      refine Eq.trans ?_ h
      apply H_recode
      intro i j _
      rw [vec_pair]
      simp only [pair,Prod.mk.injEq,x,y,and_comm]
    have hy : H p y s = (k:ℝ)*P.B.h := by
      have h := vec_entropy (ι:=Fin k) P.law P.Y P.side
      rw [Fintype.card_fin] at h
      exact h
    rw [H_chain,hy] at hj
    linarith only [hj]
  have hu : H p u s = ∑ i, P.target (r i) 1 :=
    Joint.H_pi P.law (fun i w => (1:ℚ) • P.X w + r i • P.Y w) P.side
  have h := Recover.decoder p (pair a u) x b y s (by
    intro i j _ he
    have eq (w) : a w + b w = ∑ t, u w t := by
      simp only [a,b,u,Limit.total,total,one_smul,Finset.sum_add_distrib]
    have ha := (Prod.mk.inj he).1
    have hb := (Prod.mk.inj he).2
    apply add_left_cancel (a:=a i)
    rw [eq,ha,hb,eq])
    (fun _ _ _ e => total_dep _ _ e)
    (by
      intro i j _ hy he
      funext l
      have h1 : P.Y (i l) = P.Y (j l) := congrFun hy l
      have h2 : u i l = u j l := congrFun (Prod.mk.inj he).2 l
      simp only [u,one_smul,h1,add_left_inj] at h2
      exact h2)
  have he := h.trans (H_subadd p (conditioning p) a u s)
  rw [hx,hu] at he
  exact he

lemma list_cost (hk : 0 < k) :
    (P.combination r).B.h ≤ (copies P.A k).h + (k:ℝ)*P.avg r := by
  have h := P.recover_list r
  unfold avg D
  rw [mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
  linarith only [h]

lemma batch_next (hk : 0 < k) (j n : ℕ) :
    (P.batch r (j+1) n).B.h ≤
      (P.batch r j (k*n)).A.h + (k:ℝ)*(P.batch r j n).avg r := by
  rw [← list_batch,← (copy_batch _ _ _ _ _).1]
  exact (P.batch r j n).list_cost r hk

end Projections.Many.Sample
