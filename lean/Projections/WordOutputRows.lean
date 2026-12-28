import Projections.WordOutputCube
import Projections.WordRootDefs

/-! # Expanding and bounding each signed matrix row -/

noncomputable section
namespace Projections.WordOutput
open SlopesFinite SlopesFinite.State ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
open Polar Many
attribute [local instance] State.finite

variable {k m L : ℕ} {J : Type} [Fintype J] [DecidableEq J] (P : Sample)

private theorem expand {G : Type} [AddCommGroup G] [Module ℚ G]
    {W : Type} {wt : W → ℚ} {M : Matrix J J ℚ} (x : J → G) (i : J)
    {w : Fin L → W} {j : Fin L → J} {e : Fin L → ℚ}
    (he : ∀ u, M i u = ∑ t : Fin L, if j t = u then e t * wt (w t) else 0) :
    act M x i = ∑ t, wt (w t) • (e t • x (j t)) := by
  unfold act
  simp only [he,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [mul_comm,mul_smul]

/-- One coordinate of the difference, with a disjoint slot for each
occurrence on the left and on the right. -/
theorem row (r : Fin k → ℚ) (A B : Matrix J J ℚ)
    (ra : WordRoot.Row (word (m:=m) r) A L) (rb : WordRoot.Row (word (m:=m) r) B L)
    (l : ℕ) (i : J) :
    let U := cube P J
    H (prod U.law U.law) (fun x => (act A (U.value x.1) - act B (U.value x.2)) i)
        (split U.side U.side) ≤
    P.block r m ((2*L)*l) + ((2*L:ℕ):ℝ)*(P.g (l+1)-P.g l) := by
  obtain ⟨wa,ja,ea,sa,ha⟩ := ra i
  obtain ⟨wb,jb,eb,sb,hb⟩ := rb i
  let U := cube P J
  let p := prod U.law U.law
  let s := split U.side U.side
  let left := DrawMap.left U.law U.side U.law U.side
  let right := DrawMap.right U.law U.side U.law U.side
  let u : Fin L ⊕ Fin L → DrawMap p s P.law P.side :=
    Sum.elim (fun t => left.thenMap (DrawMap.coordinate P.law P.side (ja t)))
      (fun t => right.thenMap (DrawMap.coordinate P.law P.side (jb t)))
  let ε : Fin L ⊕ Fin L → ℚ := Sum.elim ea (fun t => -eb t)
  let w : Fin L ⊕ Fin L → Fin m → Fin k := Sum.elim wa wb
  have he (t) : ε t = 0 ∨ ε t = 1 ∨ ε t = -1 := by
    rcases t with t|t
    · exact sa t
    · change -eb t = 0 ∨ -eb t = 1 ∨ -eb t = -1
      rcases sb t with h|h|h <;> simp [h]
  have hf :
      (fun x => ∑ t, word r (w t) • (ε t • P.Y ((u t).f x))) =
      (fun x : U.Ω × U.Ω => (act A (U.value x.1) - act B (U.value x.2)) i) := by
    funext x
    rw [Pi.sub_apply,expand _ _ ha,expand _ _ hb]
    simp only [w,ε,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,neg_smul,smul_neg,
      Finset.sum_neg_distrib,sub_eq_add_neg]
    rfl
  have h := mask P r w l p s u ε he
  rw [hf,show Fintype.card (Fin L ⊕ Fin L) = 2*L by simp [two_mul]] at h
  exact h

/-- The entropy cost per coordinate is bounded independently of the
dimension of the commuting matrices. -/
theorem row_cost (r : Fin k → ℚ) (A B : Matrix J J ℚ)
    (ra : WordRoot.Row (word (m:=m) r) A L) (rb : WordRoot.Row (word (m:=m) r) B L)
    (l : ℕ) :
    dist (cube P J) (act A) (act B) ≤
      (Fintype.card J:ℝ)*(P.block r m ((2*L)*l) - P.B.h +
        ((2*L:ℕ):ℝ)*(P.g (l+1)-P.g l)) := by
  let U := cube P J
  let p := prod U.law U.law
  let s := split U.side U.side
  let T := fun x : U.Ω × U.Ω => act A (U.value x.1) - act B (U.value x.2)
  let C := P.block r m ((2*L)*l) + ((2*L:ℕ):ℝ)*(P.g (l+1)-P.g l)
  have hu := H_tuple_le p (conditioning p) (fun _ => ()) (fun i x => T x i) s
  rw [H_const,zero_add] at hu
  have h : H p T s ≤ ∑ _ : J, C := by
    refine le_trans (le_of_eq (H_recode p T _ s ?_)) (hu.trans ?_)
    · intro x y _
      simp [pair]
    · apply Finset.sum_le_sum
      intro i _
      exact row P r A B ra rb l i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [dist,cube_h]
  change H p T s - _ ≤ _
  unfold C at h
  linarith only [h]

end Projections.WordOutput
