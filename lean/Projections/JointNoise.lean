/- Adapted from Astra, sum-difference-rational-complexity, Apache-2.0.
   Modified for this project. Shared input information bound with independent
   noise of variable width and arbitrary row functions. -/
import SlopesTheoremB

namespace Projections.Joint
open SlopesFinite SlopesFinite.State SlopesFinite.Polynomial ReuseEntropy
  ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section
variable {A B C S G ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]

theorem H_pi (p : Law A) (x : ι → A → G) (s : A → S) :
    H (piLaw (fun _ : ι => p)) (fun w i => x i (w i)) (fun w i => s (w i)) =
      ∑ i : ι, H p (x i) s := by
  let P := fun _ : ι => p
  have h (w : ι → A) : Real.log (cp (piLaw P) (fun t i => x i (t i)) (fun t i => s (t i)) w) =
       ∑ i, Real.log (cp p (x i) s (w i)) := by
    rw [cp_piLaw P x (fun _ => s),Real.log_prod]
    exact fun i _ => (cp_pos p (x i) s (w i)).ne'
  change H (piLaw P) _ _ = _
  unfold H
  simp_rw [h,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [neg_mul,Finset.sum_neg_distrib,P] using
    congrArg Neg.neg (expect_coordinate P i (fun u => Real.log (cp p (x i) s u)))

variable [AddCommGroup G]

theorem shift (p : Law A) (q : Law B) (x : A → G) (z : B → G)
    (c : A → C) (s : B → S) :
    H (prod p q) (fun w => x w.1 + z w.2) (pair (split c s) Prod.fst) = H q z s := by
  trans H (prod p q) (fun w => z w.2) (pair (split c s) Prod.fst)
  · apply H_recode
    intro v w h
    have eq : v.1 = w.1 := congrArg Prod.snd h
    rw [eq,add_left_cancel_iff]
  trans H (prod p q) (fun w => z w.2) (split (pair c id) s)
  · apply H_side
    intro v w
    simp [pair,split,and_assoc,and_comm]
  exact H_right _ _ _ _ _

theorem noise_le (p : Law A) (q : Law B) (x : A → G) (z : B → G)
    (c : A → C) (s : B → S) :
    H p x c ≤ H (prod p q) (fun w => x w.1 + z w.2) (split c s) := by
  let k := pair (split c s) (Prod.snd : A × B → B)
  refine le_trans ?_ (conditioning (prod p q) _ k Prod.fst)
  apply le_of_eq
  trans H (prod p q) (fun w => x w.1) (split c (pair s id))
  · exact (H_left _ _ _ _ _).symm
  trans H (prod p q) (fun w => x w.1) k
  · apply H_side
    intro v w
    simp [k,pair,split,and_assoc]
  apply H_recode
  intro v w h
  have eq := congrArg Prod.snd h
  change v.2 = w.2 at eq
  rw [eq,add_right_cancel_iff]

/-- All rows may depend on the same arbitrary finite source. Each observed
row adds an independent draw of noise to its source value. -/
theorem shared (p : Law A) (q : Law B) (f : ι → A → G) (z : ι → B → G)
    (c : A → C) (s : B → S) (α : ι → G →+ G) :
    H p (fun w => ∑ i, α i (f i w)) c ≤ H (piLaw (fun _ : ι => q)) (fun w => ∑ i, α i (z i (w i))) (fun w i => s (w i)) +
    ∑ i, (H (prod p (piLaw (fun _ : ι => q))) (fun w => f i w.1 + z i (w.2 i))
      (split c (fun w j => s (w j))) - H q (z i) s) := by
  let Q := piLaw (fun _ : ι => q)
  let P := prod p Q
  let d := fun (w : ι → B) j => s (w j)
  let k := split c d
  let X := fun (a : A) i => f i a
  let Z := fun (w : ι → B) i => z i (w i)
  let R := fun w : A × (ι → B) => X w.1 + Z w.2
  let F := fun v : ι → G => ∑ i, α i (v i)
  let total := fun w : A × (ι → B) => F (X w.1) + F (Z w.2)
  have hs := noise_le p Q (F ∘ X) (F ∘ Z) c d
  change H p _ c ≤ H P total k at hs
  have he : F ∘ R = total := by
    funext w
    simp only [F,R,total,Function.comp_apply,Pi.add_apply,map_add,Finset.sum_add_distrib]
  have hd := dpi_of_conditioning P (conditioning P) Prod.fst R k F
  rw [he] at hd
  unfold I at hd
  have ht : H P total (pair k Prod.fst) = H (piLaw (fun _ : ι => q)) (fun w => ∑ i, α i (z i (w i))) (fun w i => s (w i)) :=
    shift p Q (F ∘ X) (F ∘ Z) c d
  have hr : H P R (pair k Prod.fst) = ∑ i : ι, H q (z i) s :=
    (shift p Q X Z c d).trans (H_pi q z s)
  have hub : H P R k ≤ ∑ i, H P (fun w => R w i) k := by
    have hu := H_tuple_le P (conditioning P) (fun _ => ()) (fun i w => R w i) k
    rw [H_const,zero_add] at hu
    refine le_trans (le_of_eq (H_recode P R _ k ?_)) hu
    intro v w _
    simp [pair]
  rw [Finset.sum_sub_distrib]
  change H p (F ∘ X) c ≤ _ + ((∑ i, H P (fun w => R w i) k) - ∑ i : ι, H q (z i) s)
  linarith only [hs,hd,ht,hr,hub]

end
end Projections.Joint
