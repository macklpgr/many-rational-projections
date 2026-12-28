import Projections.LimitLaw
import Projections.PolarInfo

/-! Exact entropy identities for the two branches of a sum split. -/
noncomputable section
open SlopesFinite ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
namespace Projections.Limit
open Polar

variable {A S G K B : Type} [Fintype A]

lemma H_vec (p : Law A) (x : A → B) (s : A → S) (n : ℕ) :
    H (repeatLaw p n) (vector x n) (vector s n) = (n:ℝ)*H p x s := by
  have h := Joint.H_pi p (fun _ : Fin n => x) s
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h

lemma H_last (p : Law A) (x : A → B) (s : A → S) (k : ℕ) :
    H (repeatLaw p (k+1)) (lastVec x k) (vector s (k+1)) = (k:ℝ)*H p x s := by
  rw [← H_vec]
  exact H_restrict p (Fin.succEmb k) (vector x k) (fun _ => s)

omit [Fintype A] in
lemma vec_pair_eq (x : A → B) (y : A → G) (n : ℕ) (u v : Fin n → A) :
    vector (pair x y) n u = vector (pair x y) n v ↔
    vector x n u = vector x n v ∧ vector y n u = vector y n v := by
  simp only [vector,funext_iff,pair,Prod.mk.injEq,forall_and]

variable [AddCommGroup G]

omit [Fintype A] in
lemma total_congr (x : A → G) {n : ℕ} {u v : Fin n → A}
    (h : vector x n u = vector x n v) : total x n u = total x n v :=
  Finset.sum_congr rfl (fun i _ => congrFun h i)

omit [Fintype A] in
lemma pivot_equiv (x : A → G) (k : ℕ) (u v : Fin (k+1) → A) :
    vector x (k+1) u = vector x (k+1) v ↔
    total x (k+1) u = total x (k+1) v ∧ lastVec x k u = lastVec x k v := by
  constructor
  · exact fun h => ⟨total_congr _ h,funext fun i => congrFun h i.succ⟩
  rintro ⟨ht,hf⟩
  have he : (∑ i : Fin k, x (u i.succ)) = ∑ i : Fin k, x (v i.succ) :=
    Finset.sum_congr rfl (fun i _ => congrFun hf i)
  rw [total,total,Fin.sum_univ_succ,Fin.sum_univ_succ,he] at ht
  funext i
  exact Fin.cases (add_right_cancel ht) (fun j => congrFun hf j) i


lemma pivot_chain (p : Law A) (x : A → G) (s : A → S) (k : ℕ) :
    H (repeatLaw p (k+1)) (total x (k+1)) (vector s (k+1)) +
    H (repeatLaw p (k+1)) (lastVec x k) (pair (vector s (k+1)) (total x (k+1))) =
      ((k:ℝ)+1)*H p x s := by
  rw [← H_chain, ← Nat.cast_add_one, ← H_vec]
  apply H_recode
  intro u v _
  exact Prod.mk.injEq _ _ _ _ ▸ (pivot_equiv x k u v).symm

lemma pivot_loss (p : Law A) (x : A → G) (s : A → S) (k : ℕ)
    (z : (Fin (k+1) → A) → K)
    (h : ∀ u v, z u = z v → total x (k+1) u = total x (k+1) v) :
    ((k:ℝ)+1)*H p x s - H (repeatLaw p (k+1)) (total x (k+1)) (vector s (k+1)) -
      H (repeatLaw p (k+1)) (lastVec x k) (pair (vector s (k+1)) z) =
    I (repeatLaw p (k+1)) z (vector x (k+1)) (pair (vector s (k+1)) (total x (k+1))) := by
  rw [← pivot_chain p x s k,add_sub_cancel_left]
  unfold I
  congr 1
  · apply H_recode
    intro u v e
    exact (and_iff_right (congrArg Prod.snd e)).symm.trans (pivot_equiv x k u v).symm
  · refine Eq.trans ?_ (H_side _ _ (pair (vector s (k+1)) z) _ ?_)
    · apply H_recode
      intro u v e
      exact (and_iff_right (h _ _ (congrArg Prod.snd e))).symm.trans (pivot_equiv x k u v).symm
    intro u v
    simp only [pair,Prod.mk.injEq]
    exact ⟨fun e => ⟨⟨e.1,h _ _ e.2⟩,e.2⟩,fun e => ⟨e.1.1,e.2⟩⟩


variable (T : Triple)

def leak (k : ℕ) : ℝ := ((k:ℝ)+1)*T.M - (coarse T (k+1)).M - (fine T k).M

omit [Fintype A] in
lemma tot_pair {B : Type} [AddCommGroup B]
    (x : A → G) (y : A → B) (n : ℕ) :
    total (pair x y) n = pair (total x n) (total y n) := by
  funext w
  apply Prod.ext
  · exact map_sum (AddMonoidHom.fst G B) (fun i => pair x y (w i)) _
  · exact map_sum (AddMonoidHom.snd G B) (fun i => pair x y (w i)) _

omit [Fintype A] [AddCommGroup G] in
lemma last_pair (x : A → G) (y : A → B) (n : ℕ) (u v : Fin (n+1) → A) :
    lastVec (pair x y) n u = lastVec (pair x y) n v ↔
    pair (lastVec x n) (lastVec y n) u = pair (lastVec x n) (lastVec y n) v := by
  simp only [lastVec,funext_iff,pair,Prod.mk.injEq,forall_and]

lemma coarse_M (n : ℕ) : (coarse T n).M = T.M + T.g n := by
  rw [Triple.g,add_sub_cancel]
  rfl

lemma joint_split (k : ℕ) :
    (coarse T (k+1)).joint + (fine T k).joint = ((k:ℝ)+1)*T.joint := by
  have e := pivot_chain T.law (pair T.X T.Y) T.side k
  rw [tot_pair,H_recode _ (lastVec (pair T.X T.Y) k)
    (pair (lastVec T.X k) (lastVec T.Y k)) _ (fun u v _ => last_pair _ _ _ u v)] at e
  exact e

lemma leak_exact (k : ℕ) :
    leak T k = I (coarse T (k+1)).law (pair (coarse T (k+1)).X (coarse T (k+1)).Y)
      (vector T.X (k+1)) (pair (coarse T (k+1)).side (coarse T (k+1)).X) := by
  have h := pivot_loss T.law T.X T.side k
    (pair (total T.X (k+1)) (total T.Y (k+1))) (fun u v e => congrArg Prod.fst e)
  rw [T.hX] at h
  unfold leak
  rw [← (coarse T (k+1)).hX,← (fine T k).hX]
  exact h

lemma leak_pos (k : ℕ) : 0 ≤ leak T k := by
  rw [leak_exact]
  exact I_nonneg _ _ _ _

lemma D_split (k : ℕ) :
    (coarse T (k+1)).D + (fine T k).D = ((k:ℝ)+1)*T.D - 2 * leak T k := by
  unfold Triple.D leak
  linarith only [joint_split T k]


lemma leak_tag (k : ℕ) :
    leak T k = T.g (k+1) - T.mix 0 (k+1) - (coarse T (k+1)).D := by
  let C := coarse T (k+1)
  rw [leak_exact,I_symmetry]
  change I C.law (vector T.X (k+1)) (pair C.X C.Y) (pair C.side C.X) = _
  have h0 : H C.law (pair C.X C.Y) (pair C.side C.X) = C.tag.h := by
    change _ = H C.law C.Y (pair C.side C.X)
    apply H_recode
    intro i j he
    simp only [pair,Prod.mk.injEq,show C.X i = C.X j from congrArg Prod.snd he,true_and]
  have h1 : H C.law (pair C.X C.Y) (pair (pair C.side C.X) (vector T.X (k+1))) =
      (copies T.tag (k+1)).h := by
    change _ = H C.law C.Y (vector (pair T.side T.X) (k+1))
    refine (H_recode _ _ C.Y _ ?_).trans (H_side _ _ _ _ ?_)
    · intro i j he
      have hx : C.X i = C.X j := congrArg Prod.snd (congrArg Prod.fst he)
      simp only [pair,Prod.mk.injEq,hx,true_and]
    · intro i j
      rw [vec_pair_eq]
      simp only [pair,Prod.mk.injEq]
      exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,total_congr _ e.2⟩,e.2⟩⟩
  unfold I
  rw [h0,h1,C.h_tag,T.mix_tag]
  change C.M - C.D - _ = _ - C.D
  have h2 : C.M = T.M + T.g (k+1) := coarse_M _ _
  rw [h2]
  ring

lemma coarse_gain (n m : ℕ) :
    (coarse T n).g m = T.g (m*n) - T.g n := by
  have e : (copies (coarse T n).base m).h = (copies T.base (m*n)).h :=
    State.h_Iso (copiesMul T.base m n)
  rw [Triple.g, e,coarse_M]
  unfold Triple.g
  ring


lemma total_lower (p : Law A) (x : A → G) (s : A → S) (k : ℕ) :
    H p x s ≤ H (repeatLaw p (k+1)) (total x (k+1)) (vector s (k+1)) := by
  have h := Recover.cond_mono (repeatLaw p (k+1)) (lastVec x k)
    (pair (vector s (k+1)) (total x (k+1))) (vector s (k+1))
    (fun i j h => congrArg Prod.fst h)
  linarith only [h,pivot_chain p x s k,H_last p x s k]

lemma fine_lower (p : Law A) (x : A → G) (s : A → S) (k : ℕ) (t : A → B)
    (hx : ∀ i j, x i = x j → t i = t j) :
    (k:ℝ) * H p t s - (H (repeatLaw p (k+1)) (total x (k+1)) (vector s (k+1)) - H p x s)
       ≤ H (repeatLaw p (k+1)) (lastVec t k) (pair (vector s (k+1)) (total x (k+1))) := by
  let q := repeatLaw p (k+1)
  let c := vector s (k+1)
  let y := total x (k+1)
  have h : I q (lastVec t k) y c ≤ I q (lastVec x k) y c := by
    unfold I
    apply sub_le_sub_left
    apply Recover.cond_mono
    intro i j e
    exact Prod.ext (Prod.mk.inj e).1
      (funext fun l => hx _ _ (congrFun (Prod.mk.inj e).2 l))
  rw [I_symmetry q (lastVec t k), I_symmetry q (lastVec x k)] at h
  unfold I at h
  dsimp only [q,c,y] at h
  rw [H_last,H_last] at h
  linarith only [h,pivot_chain p x s k]


lemma coarse_target (a b : ℤ) (k : ℕ) :
    T.target a b ≤ (coarse T (k+1)).target a b := by
  have e : total (fun w => b • T.X w + a • T.Y w) (k+1) =
      fun w => b • total T.X (k+1) w + a • total T.Y (k+1) w := by
    funext w
    simp only [total,Finset.sum_add_distrib,Finset.smul_sum]
  have h := total_lower T.law (fun w => b • T.X w + a • T.Y w) T.side k
  rw [e] at h
  exact h

lemma fine_target (a b : ℤ) (k : ℕ) :
    (k:ℝ)*T.target a b - (2*T.g (k+1) + T.D) ≤ (fine T k).target a b := by
  have h := fine_lower T.law (pair T.X T.Y) T.side k
    (fun w => b • T.X w + a • T.Y w)
    (fun i j e => congrArg (fun w : T.V × T.V => b • w.1 + a • w.2) e)
  rw [tot_pair] at h
  change (k:ℝ)*T.target a b - ((coarse T (k+1)).joint - T.joint) ≤
    (fine T k).target a b at h
  refine le_trans (sub_le_sub_left ?_ _) h
  have h0 := (coarse T (k+1)).D_nonneg
  unfold Triple.D at *
  rw [coarse_M] at h0
  linarith only [h0]

end Projections.Limit

