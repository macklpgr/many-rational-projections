import Projections.WordRegular

/-! # Flattening products of independent observations -/
noncomputable section
namespace Projections.Many
open Polar SlopesFinite ReuseEntropy ReuseEntropy.IndependentBlocks
attribute [local instance] State.finite

variable {I J U A S G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype U] [DecidableEq U] [Fintype A] [AddCommGroup G] [Module ℚ G]

lemma change_index (p : Law A) (x : A → G) (s : A → S)
    (a : I → ℚ) (b : J → ℚ) (e : J ≃ I) (he : ∀ i, b i = a (e i)) :
    H (copiesLaw J p) (total b x) (vec J s) =
      H (copiesLaw I p) (total a x) (vec I s) := by
  apply H_congr _ _ (renameEquiv e)
  · intro w
    exact (e.symm.prod_comp (fun i => p.wt (w i))).symm
  · intro u v
    change vec J s u = vec J s v ↔ vec J s u ∘ e.symm = vec J s v ∘ e.symm
    exact ⟨fun h => congrArg (· ∘ e.symm) h,fun h =>
      funext (fun i => by simpa using congrFun h (e i))⟩
  · have eq (w : J → A) : total a x (renameEquiv e w) = total b x w := by
      unfold total
      rw [← e.sum_comp (fun i => a i • x (renameEquiv e w i))]
      simp only [he,renameEquiv,Equiv.coe_fn_mk,Function.comp_apply,Equiv.symm_apply_apply]
    intro u v _
    rw [eq,eq]

lemma flatten (p : Law A) (x : A → G) (s : A → S)
    (a : I → ℚ) (b : J → ℚ) (c : U → ℚ) (e : I × J ≃ U)
    (he : ∀ i j, c (e (i,j)) = a i * b j) :
    H (copiesLaw I (copiesLaw J p)) (total a (total b x)) (vec I (vec J s)) =
      H (copiesLaw U p) (total c x) (vec U s) := by
  refine Eq.trans ?_ (change_index p x s c (fun z => a z.1 * b z.2) e
    (fun z => (he z.1 z.2).symm))
  apply H_congr _ _ (Equiv.curry I J A).symm
  · intro w
    exact (Fintype.prod_prod_type (fun z : I × J => p.wt (w z.1 z.2))).symm
  · intro u v
    change (fun i j => s (u i j)) = (fun i j => s (v i j)) ↔
      (fun z : I × J => s (u z.1 z.2)) = (fun z => s (v z.1 z.2))
    simp only [funext_iff,Prod.forall]
  · have eq (w : I → J → A) :
        total (fun z : I × J => a z.1 * b z.2) x ((Equiv.curry I J A).symm w) =
        total a (total b x) w := by
      simp only [total,Fintype.sum_prod_type,mul_smul,Finset.smul_sum]
      rfl
    intro u v _
    rw [eq,eq]

abbrev Slots (k j n : ℕ) := (Fin j → Fin k) × Fin n

variable {k : ℕ}
def weights (r : Fin k → ℚ) (j n : ℕ) (i : Slots k j n) : ℚ := word r i.1

lemma slots_card (k j n : ℕ) : Fintype.card (Slots k j n) = k^j*n := by
  simp [Slots]

def prepend (k j n : ℕ) : Fin k × Slots k j n ≃ Slots k (j+1) n :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Fin.consEquiv fun _ : Fin (j+1) => Fin k).prodCongr (Equiv.refl _))

lemma prepend_weight (r : Fin k → ℚ) (j n : ℕ) (i : Fin k) (u : Slots k j n) :
    weights r (j+1) n (prepend k j n (i,u)) = r i * weights r j n u := by
  change word r (Fin.cons i u.1) = r i * word r u.1
  rw [word,Fin.prod_univ_succ]
  simp [word]

def replicate (k j n m : ℕ) : Fin m × Slots k j n ≃ Slots k j (m*n) where
  toFun v := (v.2.1,finProdFinEquiv (v.1,v.2.2))
  invFun w := ((finProdFinEquiv.symm w.2).1,w.1,(finProdFinEquiv.symm w.2).2)
  left_inv v := by simp
  right_inv w := Prod.ext rfl (finProdFinEquiv.apply_symm_apply _)

namespace Sample
variable (P : Sample) (r : Fin k → ℚ)
abbrev batch (j n : ℕ) := P.combination (weights r j n)

lemma copy_batch (j n m : ℕ) :
    (copies (P.batch r j n).A m).h = (P.batch r j (m*n)).A.h ∧
    (copies (P.batch r j n).B m).h = (P.batch r j (m*n)).B.h := by
  have h (x : P.Ω → P.V) := flatten P.law x P.side (fun _ : Fin m => (1:ℚ))
    (weights r j n) (weights r j (m*n)) (replicate k j n m)
    (fun i u => by rw [one_mul]; rfl)
  have hh (x : P.Ω → P.V) :
      total (fun _ : Fin m => (1:ℚ)) (total (weights r j n) x) =
      Limit.total (total (weights r j n) x) m := by
    funext w
    simp only [total,one_smul,Limit.total]
  have hx := h P.X
  have hy := h P.Y
  rw [hh] at hx hy
  exact ⟨hx,hy⟩

lemma list_batch (j n : ℕ) :
    ((P.batch r j n).combination r).B.h = (P.batch r (j+1) n).B.h :=
  flatten P.law P.Y P.side r (weights r j n) (weights r (j+1) n) (prepend k j n)
    (prepend_weight r j n)

lemma block_eq (j n : ℕ) : P.block r j n = (P.batch r j n).B.h := rfl

lemma zero_batch (n : ℕ) :
    (P.batch r 0 n).A.h = (copies P.A n).h ∧
    (P.batch r 0 n).B.h = (copies P.B n).h := by
  let e : Slots k 0 n ≃ Fin n := Equiv.uniqueProd _ _
  have h (x : P.Ω → P.V) := change_index P.law x P.side (fun _ : Fin n => (1 : ℚ))
    (weights r 0 n) e (fun i => by simp [weights,word])
  have hh (x : P.Ω → P.V) :
      total (fun _ : Fin n => (1:ℚ)) x = Limit.total x n := by
    funext w
    simp only [total,one_smul,Limit.total]
  have hx := h P.X
  have hy := h P.Y
  rw [hh] at hx hy
  exact ⟨hx,hy⟩

end Sample
end Projections.Many
