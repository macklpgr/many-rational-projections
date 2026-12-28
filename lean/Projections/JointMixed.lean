/- Adapted from Astra, sum-difference-rational-complexity, Apache-2.0.
   Modified for this project. Charge each signed letter only once by
   sharing a single independent anchor between the two signs. -/
import Projections.JointApply

namespace Projections.Joint
open SlopesFinite SlopesFinite.State SlopesFinite.Polynomial SlopesFinite.Recover
  ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section
variable {G ι A : Type} [AddCommGroup G] [Fintype ι] [DecidableEq ι] [Fintype A]
attribute [local instance] State.finite

theorem gain_nonneg (Y : State G) (a : G →+ G) : 0 ≤ gain Y a := by
  rw [← bare_cost]
  apply sub_nonneg.mpr
  exact added_ge_left Y.law Y.law Y.value ((-a) ∘ Y.value)
    (fun _ => ()) (fun _ => ())

def anchor (a : ι → G →+ G) : Option ι → G →+ G
  | none => AddMonoidHom.id G
  | some i => -a i

def observer (z : A → G) (a : ι → G →+ G) (w : Option ι → A) :=
  z (w none) - ∑ i, a i (z (w (some i)))

theorem observer_le (Z : State G) (a : ι → G →+ G) :
    entropy (piLaw (fun _ : Option ι => Z.law)) (observer Z.value a) - Z.H0 ≤
      ∑ i, gain Z (a i) := by
  have h := total_except Z.bare (anchor a) none rfl
  rw [Fintype.sum_option] at h
  simp only [↓reduceIte,zero_add,Option.some_ne_none,anchor,bare_cost] at h
  refine le_trans (le_of_eq (congrArg (· - Z.H0) ?_)) h
  have he : observer Z.value a = fun w => ∑ i, anchor a i (Z.value (w i)) := by
    funext w
    simp [observer,anchor,Fintype.sum_option,sub_eq_add_neg,Finset.sum_neg_distrib]
  rw [he]
  apply H_side
  intro v w
  exact ⟨fun _ => rfl,fun _ => rfl⟩

def someEmb : ι ↪ Option ι := ⟨some, fun _ _ e => Option.some.inj e⟩

theorem hidden (p : Law A) (z : A → G) :
    H (piLaw (fun _ : Option ι => p)) (fun w => z (w none))
      (pair (fun _ => ()) (fun w i => w (some i))) = entropy p z := by
  let s := fun i : Option ι => fun x : A => if i = none then (none : Option A) else some x
  let q := fun _ : Option ι => p
  have he : H (piLaw q) (fun w => z (w none)) (pair (fun _ => ()) (fun w i => w (some i))) =
      H (piLaw q) (fun w => z (w none)) (fun w i => s i (w i)) := by
    apply H_side
    intro v w
    simp [pair,funext_iff,s,Option.forall]
  rw [he,H_coordinate q none z s]
  apply H_side
  intro v w
  simp [s]

theorem mixed (Z : State G) (a : ι → G →+ G) (b : ι → Bool) :
    entropy (piLaw (fun _ : ι => Z.law)) (fun w => ∑ i, signed (b i) (a i) (Z.value (w i))) -
      Z.H0 ≤ ∑ i, gain Z (a i) := by
  let p := Z.law
  let q := piLaw (fun _ : Option ι => p)
  let L := fun i => if b i then a i else 0
  let R := fun i => if b i then 0 else a i
  let l := observer Z.value L
  let r := observer Z.value R
  let D := fun w : Option ι → Z.Ω => fun i => w (some i)
  let U := fun w : ι → Z.Ω => ∑ i, signed (b i) (a i) (Z.value (w i))
  let T := U ∘ D
  have eq (w : Option ι → Z.Ω) : T w = l w - r w := by
    dsimp only [T,U,D,Function.comp_apply,l,r,observer]
    rw [sub_sub_sub_cancel_left,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : b i <;> simp [signed,L,R,h]
  have ht : entropy q T = entropy (piLaw (fun _ : ι => p)) U := by
    refine Eq.trans ?_ ((H_restrict p someEmb U (fun _ _ => ())).trans ?_)
    · apply H_side
      intro v w
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · apply H_side
      intro v w
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  have h := decoder q (pair l r) (fun w => Z.value (w none)) T D (fun _ => ())
    (by
      intro i j _ e
      rw [eq,eq,show l i = l j from congrArg Prod.fst e,show r i = r j from congrArg Prod.snd e])
    (by intro i j _ e; exact congrArg U e)
    (by
      intro i j _ ed ec
      let F := fun w : ι → Z.Ω => ∑ u, L u (Z.value (w u))
      have h1 : Z.value (i none) - F (D i) = Z.value (j none) - F (D j) := congrArg Prod.fst ec
      rw [ed] at h1
      exact sub_left_inj.mp h1)
  change entropy q T + H q _ (pair _ D) ≤ entropy q (pair l r) at h
  have he : H q (fun w => Z.value (w none)) (pair (fun _ => ()) D) = Z.H0 :=
    hidden p Z.value
  rw [he,ht] at h
  have hub : entropy q (pair l r) ≤ entropy q l + entropy q r := H_subadd _ (conditioning _) _ _ _
  have hl : entropy q l - Z.H0 ≤ ∑ i, gain Z (L i) := observer_le Z L
  have hr : entropy q r - Z.H0 ≤ ∑ i, gain Z (R i) := observer_le Z R
  have hs : (∑ i, gain Z (L i)) + (∑ i, gain Z (R i)) = ∑ i, gain Z (a i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : b i <;> simp [L,R,h,gain_zero]
  change entropy (piLaw (fun _ : ι => p)) U - Z.H0 ≤ _
  linarith only [hl,hr,h,hub,hs]

end
end Projections.Joint
