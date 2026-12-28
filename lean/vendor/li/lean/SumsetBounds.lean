import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Abel

section

/-! # Growth of signed triples

A minimum-growth subset proof of the special case of Plünnecke–Ruzsa
for sums and differences, following Petridis. -/
open Finset
open scoped Classical
noncomputable section
namespace Dilates
variable {V : Type} [AddCommGroup V]

def plus (A B : Finset V) : Finset V := image₂ (· + ·) A B
def minus (A B : Finset V) : Finset V := image₂ (· - ·) A B

theorem triangle (U W X : Finset V) :
    (minus U W).card * X.card ≤ (plus X U).card * (plus X W).card := by
  let D := minus U W
  have h (d : ↥D) : ∃ u : U, ∃ w : W, u.val - w.val = d.val := by
    obtain ⟨u,hu,w,hw,e⟩ := mem_image₂.mp d.property
    exact ⟨⟨u,hu⟩,⟨w,hw⟩,e⟩
  choose u w hu using h
  let f (z : D × X) : ↥(plus X U) × ↥(plus X W) :=
    (⟨z.2.val+(u z.1).val,mem_image₂.mpr ⟨_,z.2.property,_,(u z.1).property,rfl⟩⟩,
     ⟨z.2.val+(w z.1).val,mem_image₂.mpr ⟨_,z.2.property,_,(w z.1).property,rfl⟩⟩)
  have hinj : Function.Injective f := by
    rintro ⟨d,x⟩ ⟨e,y⟩ he
    have h₁ : x.val+(u d).val = y.val+(u e).val := congrArg (fun p => p.1.val) he
    have h₂ : x.val+(w d).val = y.val+(w e).val := congrArg (fun p => p.2.val) he
    have hd : d = e := by
      apply Subtype.ext
      rw [← hu,← hu]
      calc
        _ = (x.val+(u d).val)-(x.val+(w d).val) := by abel
        _ = _ := by rw [h₁,h₂]; abel
    subst e
    exact Prod.ext rfl (Subtype.ext (add_right_cancel h₁))
  simpa only [D,Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hinj

theorem min_growth {X A : Finset V} {k : ℝ}
    (he : ((plus X A).card:ℝ) = k*X.card)
    (hm : ∀ Y ⊆ X, k*Y.card ≤ ((plus Y A).card:ℝ)) (C : Finset V) :
    ((plus (plus X A) C).card:ℝ) ≤ k*(plus X C).card := by
  induction C using Finset.induction_on with
  | empty => simp [plus]
  | @insert c C _ ih =>
    let Y := X.filter (fun x => x+c ∈ plus X C)
    let T (Z : Finset V) := Z.image (fun z => z+c)
    have ht (Z : Finset V) : (T Z).card = Z.card :=
      card_image_of_injective _ (fun _ _ h => add_right_cancel h)
    have hu (Z : Finset V) : plus Z (insert c C) = T Z ∪ plus Z C := image₂_insert_right
    have h₀ : T Y = T X ∩ plus X C := by
      ext z
      constructor
      · intro hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact mem_inter.mpr ⟨mem_image.mpr ⟨x,(mem_filter.mp hx).1,rfl⟩,(mem_filter.mp hx).2⟩
      · intro hz
        obtain ⟨hh,hz⟩ := mem_inter.mp hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hz⟩,rfl⟩
    have h₁ : T (plus Y A) ⊆ T (plus X A) ∩ plus (plus X A) C := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      obtain ⟨y,hy,a,ha,rfl⟩ := mem_image₂.mp hu
      obtain ⟨hy,hh⟩ := mem_filter.mp hy
      obtain ⟨x,hx,b,hb,e⟩ := mem_image₂.mp hh
      refine mem_inter.mpr ⟨mem_image.mpr ⟨_,mem_image₂.mpr ⟨y,hy,a,ha,rfl⟩,rfl⟩,
        mem_image₂.mpr ⟨_,mem_image₂.mpr ⟨x,hx,a,ha,rfl⟩,b,hb,?_⟩⟩
      change x+b = y+c at e
      rw [add_right_comm x a b,e,add_right_comm y c a]
    have hx := card_union_add_card_inter (T X) (plus X C)
    rw [← hu,← h₀,ht,ht] at hx
    have ha := card_union_add_card_inter (T (plus X A)) (plus (plus X A) C)
    have hl := card_le_card h₁
    rw [ht] at hl
    rw [← hu,ht] at ha
    have hv : (plus (plus X A) (insert c C)).card + (plus Y A).card ≤
        (plus X A).card + (plus (plus X A) C).card := by omega
    have hx' : ((plus X (insert c C)).card:ℝ) + Y.card = X.card + (plus X C).card := by
      exact_mod_cast hx
    have hv' : ((plus (plus X A) (insert c C)).card:ℝ) + (plus Y A).card ≤
        (plus X A).card + (plus (plus X A) C).card := by exact_mod_cast hv
    linarith [congrArg (fun z : ℝ => k*z) hx',hm Y (filter_subset _ _)]

def Doubles (A : Finset V) (K : ℝ) : Prop :=
  ((plus A A).card:ℝ) ≤ K*A.card ∨ ((minus A A).card:ℝ) ≤ K*A.card

theorem small_witness {A : Finset V} (ha : A.Nonempty) {K : ℝ} (h : Doubles A K) :
    ∃ X : Finset V, X.Nonempty ∧ X.card ≤ A.card ∧
      ((plus X A).card:ℝ) ≤ K*X.card ∧ ((plus X (plus A A)).card:ℝ) ≤ K^2*X.card := by
  have h₀ : ∃ B : Finset V, B.card = A.card ∧ ((plus B A).card:ℝ) ≤ K*B.card := by
    rcases h with h|h
    · exact ⟨A,rfl,h⟩
    · let B := A.image (fun x => -x)
      have hb : B.card = A.card := card_image_of_injective _ neg_injective
      have hi : plus B A ⊆ minus A A := by
        intro z hz
        obtain ⟨b,hb,a,ha,rfl⟩ := mem_image₂.mp hz
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
        exact mem_image₂.mpr ⟨a,ha,u,hu,by abel⟩
      exact ⟨B,hb,by rw [hb]; exact le_trans (Nat.cast_le.mpr (card_le_card hi)) h⟩
  obtain ⟨B,hB,h₀⟩ := h₀
  let S := B.powerset.filter Finset.Nonempty
  have hb : B.Nonempty := card_pos.mp (hB.symm ▸ card_pos.mpr ha)
  have hbs : B ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hb⟩
  let ratio := fun X : Finset V => ((plus X A).card:ℝ)/X.card
  obtain ⟨X,hx,hmin⟩ := exists_min_image S ratio ⟨B,hbs⟩
  obtain ⟨hxb,hx⟩ := mem_filter.mp hx
  have sub : X ⊆ B := mem_powerset.mp hxb
  have hx' : 0 < (X.card:ℝ) := by exact_mod_cast card_pos.mpr hx
  have hb' : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hb
  have hk := (hmin _ hbs).trans ((div_le_iff₀ hb').mpr h₀)
  have he : ((plus X A).card:ℝ) = ratio X * X.card := (div_mul_cancel₀ _ hx'.ne').symm
  have hm : ∀ Y ⊆ X, ratio X * Y.card ≤ ((plus Y A).card:ℝ) := by
    intro Y hy
    rcases eq_empty_or_nonempty Y with rfl | hne
    · simp
    · exact (le_div_iff₀ (by exact_mod_cast card_pos.mpr hne : 0 < (Y.card:ℝ))).mp
        (hmin Y (mem_filter.mpr ⟨mem_powerset.mpr (hy.trans sub),hne⟩))
  have h₁ : ((plus X A).card:ℝ) ≤ K * X.card := (div_le_iff₀ hx').mp hk
  refine ⟨X,hx,(card_le_card sub).trans_eq hB,h₁,?_⟩
  have eq : plus (plus X A) A = plus X (plus A A) := image₂_assoc add_assoc
  rw [← eq,sq,mul_assoc]
  calc
    _ ≤ ratio X * (plus X A).card := min_growth he hm A
    _ ≤ K * (plus X A).card := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (le_trans (div_nonneg (Nat.cast_nonneg _) hx'.le) hk)

theorem triple {A : Finset V} (ha : A.Nonempty) {K : ℝ} (h : Doubles A K)
    (hk : 1 ≤ K) :
    ((minus A (plus A A)).card:ℝ) ≤ K^3*A.card ∧
    ((minus (plus A A) A).card:ℝ) ≤ K^3*A.card := by
  obtain ⟨X,hx,hc,h₁,h₂⟩ := small_witness ha h
  have hx' : 0 < (X.card:ℝ) := by exact_mod_cast card_pos.mpr hx
  have hk' : 0 ≤ K := by linarith
  have h₃ : ((plus X A).card:ℝ) * (plus X (plus A A)).card ≤ K^3*A.card*X.card := by
    calc
      _ ≤ K * X.card * (K^2 * X.card) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = K^3*X.card*X.card := by ring
      _ ≤ _ := by gcongr
  constructor
  · apply le_of_mul_le_mul_right _ hx'
    exact le_trans (by exact_mod_cast triangle A (plus A A) X) h₃
  · apply le_of_mul_le_mul_right _ hx'
    rw [mul_comm ((plus X A).card:ℝ)] at h₃
    exact le_trans (by exact_mod_cast triangle (plus A A) A X) h₃

end Dilates
end
end
