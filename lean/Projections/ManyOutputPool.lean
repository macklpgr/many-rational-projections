import Projections.ManyLaw
import Projections.PolarRepeated

/-! # Pooling masked observations

A common source can supply arbitrary dependent row functions. The noises
are independent, one per observation. We bound entropy after addition of
the noise as well as the entropy of the unmasked total.
-/

noncomputable section
namespace Projections.Many.Sample
open SlopesFinite SlopesFinite.State ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
open Polar

attribute [local instance] State.finite
variable {G A S ι : Type} [AddCommGroup G] [Fintype A] [Fintype ι] [DecidableEq ι]

def obs (p : Law A) (s : A → S) (f : A → G) : State G :=
  ⟨A,inferInstance,S,p,f,s⟩

/-- Version of Joint.shared which keeps the aggregate noise on the left. -/
theorem pool (p : Law A) (s : A → S) (f : ι → A → G) (U : State G) :
    (plus (obs p s (fun w => ∑ i, f i w)) (copies U (Fintype.card ι))).h ≤
      (copies U (Fintype.card ι)).h + ∑ i, ((plus (obs p s (f i)) U).h - U.h) := by
  let Q := piLaw (fun _ : ι => U.law)
  let P := prod p Q
  let d := fun (w : ι → U.Ω) j => U.side (w j)
  let k := split s d
  let X := fun (a : A) i => f i a
  let Z := fun (w : ι → U.Ω) i => U.value (w i)
  let R := fun w : A × (ι → U.Ω) => X w.1 + Z w.2
  let F := fun v : ι → G => ∑ i, v i
  let total := fun w : A × (ι → U.Ω) => F (X w.1) + F (Z w.2)
  let T := tensor (fun _ : ι => AddMonoidHom.id G) U
  have e : T.Iso (copies U (Fintype.card ι)) :=
    relabelTensor U (fun _ : Fin (Fintype.card ι) => AddMonoidHom.id G) (Fintype.equivFin ι)
  rw [←h_Iso (plusCongr (refl _) e),←h_Iso e]
  have he : F ∘ R = total := by
    funext w
    simp only [F,R,total,Function.comp_apply,Pi.add_apply,Finset.sum_add_distrib]
  have hd := dpi_of_conditioning P (conditioning P) Prod.fst R k F
  rw [he] at hd
  unfold I at hd
  have ht : H P total (pair k Prod.fst) = T.h :=
    Joint.shift p Q (F ∘ X) (F ∘ Z) s d
  have hr : H P R (pair k Prod.fst) = ∑ _ : ι, U.h :=
    (Joint.shift p Q X Z s d).trans (Joint.H_pi U.law (fun _ : ι => U.value) U.side)
  have hub : H P R k ≤ ∑ i, (plus (obs p s (f i)) U).h := by
    have hu := H_tuple_le P (conditioning P) (fun _ => ()) (fun i w => R w i) k
    rw [H_const,zero_add] at hu
    have h : H P R k ≤ ∑ i, H P (fun w => R w i) k := by
      refine le_trans (le_of_eq (H_recode P R _ k ?_)) hu
      intro v w _
      simp [pair]
    apply h.trans
    apply Finset.sum_le_sum
    intro i _
    let src : DrawMap p s p s := ⟨id,fun _ => rfl,fun _ _ h => h⟩
    exact (src.both (DrawMap.coordinate U.law U.side i)).bound
      (fun w => f i w.1 + U.value w.2)
  rw [Finset.sum_sub_distrib]
  change H P total k ≤ T.h + _
  linarith only [hd,ht,hr,hub]

theorem many_rows (p : Law A) (s : A → S) (f : ι → A → G) (U : State G) (m : ℕ) :
    H p (fun w => ∑ i, f i w) s ≤ (copies U (Fintype.card ι*m)).h +
      ∑ i, ((plus (obs p s (f i)) (copies U m)).h - (copies U m).h) := by
  rw [←h_Iso (copiesMul U (Fintype.card ι) m)]
  exact (plus_ge _ _).trans (pool p s f (copies U m))

end Projections.Many.Sample
