import Projections.WordLaw

/-! # A sum with arbitrary scalar coefficients

The second branch keeps every original pair and reveals the combination
as one more label. This avoids any need to choose an ordering of the
index type in the entropy identities. -/
noncomputable section
namespace Projections.Many
open Polar SlopesFinite ReuseEntropy ReuseEntropy.IndependentBlocks

variable {ι A G S B : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
variable [AddCommGroup G] [Module ℚ G]

def total (c : ι → ℚ) (x : A → G) (w : ι → A) : G := ∑ i, c i • x (w i)
def vec (ι : Type) (x : A → B) (w : ι → A) : ι → B := x ∘ w
def copiesLaw (ι : Type) [Fintype ι] [DecidableEq ι] (p : Law A) : Law (ι → A) :=
  piLaw (fun _ : ι => p)

omit [DecidableEq ι] [Fintype A] in
lemma total_dep (c : ι → ℚ) (x : A → G) {u v : ι → A}
    (h : vec ι x u = vec ι x v) : total c x u = total c x v :=
  Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (congrFun h i)

omit [Fintype ι] [DecidableEq ι] [Fintype A] [AddCommGroup G] [Module ℚ G] in
lemma vec_pair (x : A → G) (y : A → B) (u v : ι → A) :
    vec ι (pair x y) u = vec ι (pair x y) v ↔
    vec ι x u = vec ι x v ∧ vec ι y u = vec ι y v := by
  simp only [funext_iff,vec,Function.comp_apply,pair,Prod.mk.injEq,forall_and]

omit [DecidableEq ι] [Fintype A] in
lemma total_pair (c : ι → ℚ) (x y : A → G) :
    total c (pair x y) = pair (total c x) (total c y) := by
  funext w
  apply Prod.ext
  · exact map_sum (AddMonoidHom.fst G G) (fun i => c i • pair x y (w i)) _
  · exact map_sum (AddMonoidHom.snd G G) (fun i => c i • pair x y (w i)) _

lemma vec_entropy (p : Law A) (x : A → B) (s : A → S) :
    H (copiesLaw ι p) (vec ι x) (vec ι s) = Fintype.card ι * H p x s := by
  have h := Joint.H_pi p (fun _ : ι => x) s
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact h

lemma total_ge (p : Law A) (x : A → G) (s : A → S) (c : ι → ℚ) (i : ι) (hi : c i = 1) :
    H p x s ≤ H (copiesLaw ι p) (total c x) (vec ι s) := by
  let b : ι → G →+ G := fun j => (c j) • AddMonoidHom.id G
  have h : b i = AddMonoidHom.id G := by simp [b,hi]
  exact listEntropy_ge p x s b i h

lemma total_split (p : Law A) (x : A → G) (s : A → S) (c : ι → ℚ) (z : (ι → A) → B)
    (hz : ∀ u v, z u = z v → total c x u = total c x v) :
    H (copiesLaw ι p) (total c x) (vec ι s) +
    H (copiesLaw ι p) (vec ι x) (pair (vec ι s) z) ≤ Fintype.card ι * H p x s := by
  rw [← vec_entropy]
  exact Recover.decoder _ _ _ _ _ _ (fun u v _ e => total_dep _ _ e)
    (fun u v _ => hz _ _) (fun _ _ _ _ e => e)

namespace Sample
attribute [local instance] State.finite
variable (P : Sample) (c : ι → ℚ)

private def relabeled : Relabel (copiesLaw ι P.law) (vec ι P.side) where
  e := Equiv.piCongrRight (fun _ : ι => P.neg.e)
  mass w := Finset.prod_congr (rfl : (Finset.univ : Finset ι) = _) (fun i _ => P.neg.mass (w i))
  cells u v := by
    change (fun i => P.side (P.neg.e (u i))) = (fun i => P.side (P.neg.e (v i))) ↔ _
    simp only [vec,funext_iff,P.neg.cells,Function.comp_apply]

abbrev combination : Sample where
  V := P.V
  add := inferInstance
  moduleQ := inferInstance
  Ω := ι → P.Ω
  finite := inferInstance
  S := ι → P.S
  law := copiesLaw ι P.law
  side := vec ι P.side
  X := total c P.X
  Y := total c P.Y
  neg := P.relabeled
  negX w := by
    change (∑ i, c i • P.X (P.neg.e (w i))) = -∑ i, c i • P.X (w i)
    simp only [P.negX, smul_neg, Finset.sum_neg_distrib]
  negY w := by
    change (∑ i, c i • P.Y (P.neg.e (w i))) = -∑ i, c i • P.Y (w i)
    simp only [P.negY, smul_neg, Finset.sum_neg_distrib]

def tag := pair (vec ι P.side) (pair (total c P.X) (total c P.Y))

abbrev remainder : Sample where
  V := ι → P.V
  add := inferInstance
  moduleQ := inferInstance
  Ω := ι → P.Ω
  finite := inferInstance
  S := (ι → P.S) × P.V × P.V
  law := copiesLaw ι P.law
  side := P.tag c
  X := vec ι P.X
  Y := vec ι P.Y
  neg := {
    e := (P.combination c).neg.e
    mass := (P.combination c).neg.mass
    cells := by
      intro u v
      let Q := P.combination c
      change (Q.side (Q.neg.e u), Q.X (Q.neg.e u), Q.Y (Q.neg.e u)) =
        (Q.side (Q.neg.e v), Q.X (Q.neg.e v), Q.Y (Q.neg.e v)) ↔
        (Q.side u, Q.X u, Q.Y u) = (Q.side v, Q.X v, Q.Y v)
      simp only [Prod.mk.injEq,Q.neg.cells,Q.negX,Q.negY,neg_inj] }
  negX w := funext fun i => P.negX (w i)
  negY w := funext fun i => P.negY (w i)

end Sample
end Projections.Many
