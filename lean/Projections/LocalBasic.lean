import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! A real cardinality convention for the localization argument, and two counting tools. -/

namespace Projections.Local
open Finset
open scoped Pointwise
noncomputable section

variable {α β : Type*}

def sz (A : Finset α) : ℝ := A.card

lemma sz_nonneg (A : Finset α) : 0 ≤ sz A := Nat.cast_nonneg _

lemma sz_pos {A : Finset α} : 0 < sz A ↔ A.Nonempty := by
  simp [sz]

lemma sz_mono {A B : Finset α} (h : A ⊆ B) : sz A ≤ sz B := by
  unfold sz
  exact_mod_cast card_le_card h

lemma sz_inj {A : Finset α} {B : Finset β} (f : α → β) (h : ∀ x ∈ A, f x ∈ B)
    (hi : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) : sz A ≤ sz B := by
  unfold sz
  exact_mod_cast card_le_card_of_injOn f (fun x hx => h x hx)
    (fun x hx y hy => hi x hx y hy)

lemma sz_sdiff [DecidableEq α] {A B : Finset α} (h : A ⊆ B) :
    sz (B \ A) = sz B - sz A := by
  rw [eq_sub_iff_add_eq]
  unfold sz
  exact_mod_cast card_sdiff_add_card_eq_card h

lemma sz_union [DecidableEq α] (A B : Finset α) : sz (A ∪ B) ≤ sz A + sz B := by
  unfold sz
  exact_mod_cast card_union_le A B

lemma sz_fiber [DecidableEq β] {A : Finset α} {B : Finset β} (f : α → β)
    (h : ∀ x ∈ A, f x ∈ B) :
    sz A = ∑ y ∈ B, sz (A.filter (fun x => f x = y)) := by
  unfold sz
  exact_mod_cast card_eq_sum_card_fiberwise (f := f) (s := A) (t := B) (fun x hx => h x hx)

lemma sum_const_sz (A : Finset α) (r : ℝ) : ∑ _x ∈ A, r = sz A * r := by
  rw [sum_const, nsmul_eq_mul, sz]

lemma sz_filter (A : Finset α) (p : α → Prop) [DecidablePred p] :
    sz (A.filter p) = ∑ a ∈ A, if p a then (1 : ℝ) else 0 := by
  rw [sum_boole, sz]

lemma sz_sum_flip (A : Finset α) (B : Finset β) (p : α → β → Prop)
    [∀ x, DecidablePred (p x)] :
    (∑ x ∈ A, sz (B.filter (p x))) = ∑ y ∈ B, sz (A.filter fun x => p x y) := by
  simp only [sz_filter]
  rw [sum_comm]

/-- A parameter c with q pairs (x, f c x) costs at least q places in A × B. -/
lemma popular {γ : Type*} [DecidableEq β] (C : Finset γ) (A : Finset α) (B : Finset β)
    (f : γ → α → β) (hi : ∀ x, Function.Injective (fun c => f c x))
    {q : ℝ} (h : ∀ c ∈ C, q ≤ sz (A.filter fun x => f c x ∈ B)) :
    sz C * q ≤ sz A * sz B := by
  rw [← sum_const_sz, ← sum_const_sz A]
  refine (sum_le_sum h).trans ?_
  rw [sz_sum_flip C A (fun c x => f c x ∈ B)]
  exact sum_le_sum fun x _ => sz_inj (fun c => f c x)
    (fun _ hc => (mem_filter.mp hc).2) (fun _ _ _ _ he => hi x he)

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def colors (E : Finset (G × G)) : Finset G :=
  (E.image Prod.fst ∪ E.image Prod.snd) ∪ E.image (fun p => -(p.1 + p.2))

lemma colors_sub {E : Finset (G × G)} {U : Finset G} :
    colors E ⊆ U ↔ ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ U ∧ -(p.1 + p.2) ∈ U := by
  constructor
  · intro h p hp
    refine ⟨h ?_, h ?_, h ?_⟩
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem Prod.fst hp))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem Prod.snd hp))
    · exact mem_union_right _ (mem_image_of_mem (fun q : G × G => -(q.1 + q.2)) hp)
  · intro h x hx
    rcases mem_union.mp hx with h₁ | h₂
    · rcases mem_union.mp h₁ with h₃ | h₄
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp h₃
        exact (h p hp).1
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp h₄
        exact (h p hp).2.1
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h₂
      exact (h p hp).2.2

def inside (E : Finset (G × G)) (U : Finset G) : Finset (G × G) :=
  E.filter (fun p => p.1 ∈ U ∧ p.2 ∈ U ∧ -(p.1+p.2) ∈ U)

lemma inside_sub (E : Finset (G × G)) (U : Finset G) : inside E U ⊆ E :=
  filter_subset _ _

lemma inside_colors (E : Finset (G × G)) (U : Finset G) : colors (inside E U) ⊆ U :=
  colors_sub.mpr fun _ hp => (mem_filter.mp hp).2

lemma inside_mono (E : Finset (G × G)) {U V : Finset G} (h : U ⊆ V) :
    inside E U ⊆ inside E V := by
  intro p hp
  obtain ⟨hp,hx,hy,hz⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,h hx,h hy,h hz⟩

lemma inside_self (E : Finset (G × G)) : inside E (colors E) = E :=
  Subset.antisymm (inside_sub _ _) fun p hp => mem_filter.mpr
    ⟨hp, colors_sub.mp (Subset.refl (colors E)) p hp⟩

lemma sz_add_le_sq {A : Finset G} (h : A.Nonempty) :
    sz (A + A) * sz A ≤ sz (A - A) ^ 2 := by
  have hp := sz_pos.mpr h
  have hq := pluennecke_ruzsa_inequality_nsmul_sub h A 2
  rw [two_nsmul] at hq
  open scoped NNRat in
    have ht : ((A + A).card : ℚ≥0) * A.card ≤ ((A - A).card : ℚ≥0) ^ 2 := by
      have hA : (0 : ℚ≥0) < A.card := by exact_mod_cast card_pos.mpr h
      refine (mul_le_mul_of_nonneg_right hq hA.le).trans_eq ?_
      field_simp
    have hm : (A + A).card * A.card ≤ (A - A).card ^ 2 := by exact_mod_cast ht
    unfold sz
    exact_mod_cast hm

lemma sz_ruzsa (A B : Finset G) :
    sz (A - A) * sz B ≤ sz (A + B) ^ 2 := by
  rw [sq]
  unfold sz
  exact_mod_cast ruzsa_triangle_inequality_sub_add_add A B A

end
end Projections.Local
