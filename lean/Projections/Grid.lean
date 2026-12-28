import Projections.Frame
import Mathlib.Tactic.FieldSimp

/-!
# The projection grid

In the moving frame each input is a multiple of a short integer
linear form. A lower bound for the first coordinate of any nontrivial
integer relation on the output makes that projection injective.
-/
open Finset
noncomputable section
namespace Projections.Frame

variable {k D C t M : ℕ}

private def points (t : ℕ) (w : ℕ × ℕ) : ℚ × ℚ :=
  (b (t:ℚ) * (t * (w.1:ℚ) + w.2), a (t:ℚ) * (-(w.1:ℚ) + t * (w.2:ℚ)))

private def square (M : ℕ) := range M ×ˢ range M

private lemma mem_square {w : ℕ × ℕ} : w ∈ square M ↔ w.1 < M ∧ w.2 < M := by
  simp [square]

private lemma form_card (hm : 0 < M) {f : ℕ × ℕ → ℚ} (i j : ℕ)
    (hij : i+j < 8*t) (c : ℚ)
    (hf : ∀ u v : ℕ, f (u,v) = c * ((i:ℚ)*u + (j:ℚ)*v)) :
    ((square M).image f).card ≤ 8*t*M := by
  apply le_trans _ (le_of_eq (card_range (8*t*M)))
  apply le_trans _ (card_image_le (f := fun z : ℕ => c * (z:ℚ)))
  apply card_le_card
  rintro x hx
  obtain ⟨⟨u,v⟩,hw,rfl⟩ := mem_image.mp hx
  obtain ⟨hu,hv⟩ := mem_square.mp hw
  refine mem_image.mpr ⟨i*u+j*v,mem_range.mpr ?_,?_⟩
  · apply lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left i hu.le) (Nat.mul_le_mul_left j hv.le))
    rw [←add_mul]
    exact Nat.mul_lt_mul_of_pos_right hij hm
  · rw [hf]
    push_cast
    rfl

private lemma vertical_card (ht : 0 < t) (hm : 0 < M) :
    ((square M).image (Prod.snd ∘ points t)).card ≤ 8*t*M := by
  apply le_trans _ (le_of_eq (card_range (8*t*M)))
  apply le_trans _ (card_image_le (f := fun z : ℕ => a (t:ℚ) * ((z:ℚ)-M)))
  apply card_le_card
  rintro x hx
  obtain ⟨⟨u,v⟩,hw,rfl⟩ := mem_image.mp hx
  obtain ⟨hu,hv⟩ := mem_square.mp hw
  change u < M at hu
  change v < M at hv
  refine mem_image.mpr ⟨M-u+t*v,mem_range.mpr ?_,?_⟩
  · apply lt_of_le_of_lt (Nat.add_le_add (Nat.sub_le M u) (Nat.mul_le_mul_left t hv.le))
    rw [show M+t*M = (1+t)*M by ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hm
  · simp only [Function.comp_apply,points,Nat.cast_add,Nat.cast_sub hu.le,Nat.cast_mul]
    ring

private lemma extra_form (ht : 0 < t) (i u v : ℕ) :
    (points t (u,v)).1 + r t i * (points t (u,v)).2 =
      (b (t:ℚ) * ((t:ℚ)^2+1) / q (t:ℚ) i) *
       (((t+i+2:ℕ):ℚ)*u + ((t+1:ℕ):ℚ)*v) := by
  have ha : a (t:ℚ) ≠ 0 := by unfold a; positivity
  have hq : q (t:ℚ) i ≠ 0 := by unfold q b; positivity
  simp only [points,r]
  field_simp
  unfold p q b
  push_cast
  ring

private lemma grid_inputs (ht : k+3 ≤ t) (hm : 0 < M) :
    Slopes.Inputs (slopes k t) ((square M).image (points t)) (8*t*M) := by
  constructor
  · rw [image_image]
    exact vertical_card (by omega) hm
  intro s hs
  rw [Slopes.proj,image_image]
  rcases hs with h|h|h
  · subst s
    refine form_card hm t 1 (by omega) (b (t:ℚ)) (fun u v => ?_)
    simp [points]
  · subst s
    refine form_card hm t (t+1) (by omega) ((t:ℚ)^2+1) (fun u v => ?_)
    simp only [Function.comp_apply,points,a,b]
    push_cast
    ring
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_range.mp hi
    refine form_card hm (t+i+2) (t+1) (by omega)
      (b (t:ℚ) * ((t:ℚ)^2+1) / q (t:ℚ) i) ?_
    exact extra_form (by omega) i

private lemma denom_pos (ht : k+3 ≤ t) :
    0 < W k D (t:ℚ) + V k D (t:ℚ) := by
  have ht' : 0 < t := by omega
  have hq (i : ℕ) : 0 < q (t:ℚ) i := by unfold q b; positivity
  have hp (i : ℕ) (hi : i ∈ range k) : 0 ≤ p (t:ℚ) i := by
    unfold p
    apply sub_nonneg.mpr
    have hi' := mem_range.mp hi
    exact_mod_cast (show i+2 ≤ t^2 from le_trans (by omega : i+2 ≤ t)
      (by rw [sq]; exact Nat.le_mul_of_pos_right _ ht'))
  apply add_pos_of_pos_of_nonneg
  · unfold W a
    exact mul_pos (by positivity) (prod_pos (fun i _ => pow_pos (hq i) _))
  · unfold V b
    refine mul_nonneg (by positivity) (sum_nonneg (fun i hi => ?_))
    exact mul_nonneg (pow_nonneg (hp i hi) _) (prod_nonneg (fun j _ => (pow_pos (hq j) _).le))

private lemma output_form (ht : k+3 ≤ t) (u v : ℕ) :
    (W k D (t:ℚ) + V k D (t:ℚ)) *
        ((points t (u,v)).1 + target k D t * (points t (u,v)).2) =
      U k D (t:ℚ) * u + Z k D (t:ℚ) * v := by
  simp only [points,target,U,Z]
  rw [mul_add,←mul_assoc (_ + _) (_ / _),mul_div_cancel₀ _ (denom_pos ht).ne']
  ring

private lemma outputs (ht : k+3 ≤ t) (hmc : C*M ≤ t^S k D)
    (hw : Witness k D t C) (hz : 0 < Z k D (t:ℚ)) :
    (Slopes.proj (target k D t) ((square M).image (points t))).card = M^2 := by
  rw [Slopes.proj,image_image,card_image_of_injOn]
  · rw [square,card_product,card_range,sq]
  rintro ⟨u,v⟩ hc ⟨u',v'⟩ hc' h
  obtain ⟨hu,_⟩ := mem_square.mp hc
  obtain ⟨hu',_⟩ := mem_square.mp hc'
  change u < M at hu
  change u' < M at hu'
  have he : U k D (t:ℚ) * u + Z k D (t:ℚ) * v =
      U k D (t:ℚ) * u' + Z k D (t:ℚ) * v' := by
    rw [←output_form ht,←output_form ht]
    exact congrArg ((W k D (t:ℚ) + V k D (t:ℚ)) * ·) h
  have huu : u = u' := by
    by_contra hn
    have hrel : U k D (t:ℚ) * ((u:ℤ) - u' : ℤ) + Z k D (t:ℚ) * ((v:ℤ) - v' : ℤ) = 0 := by
      push_cast
      linear_combination he
    have hx := hw _ _ hrel (by omega)
    have ht' : 0 < t := by omega
    have hC : 0 < C := Nat.pos_of_mul_pos_right ((pow_pos ht' (S k D)).trans_le hx)
    have hdiff : ((u:ℤ)-u').natAbs < M := by omega
    exact (Nat.mul_lt_mul_of_pos_left hdiff hC).not_ge (hmc.trans hx)
  subst u'
  exact Prod.ext rfl (Nat.cast_injective (R := ℚ)
    (mul_left_cancel₀ hz.ne' (add_left_cancel he)))

/-- A single rational grid with small projections in all input directions
and a full output, using any integer relation bound for the moving frame. -/
theorem grid (ht : k+3 ≤ t) (hm : 0 < M) (hmc : C*M ≤ t^S k D)
    (hw : Witness k D t C) (hz : 0 < Z k D (t:ℚ)) :
    ∃ E : Slopes.Points, E.Nonempty ∧ (Slopes.proj (target k D t) E).card = M^2 ∧
      Slopes.Inputs (slopes k t) E (8*t*M) := by
  refine ⟨(square M).image (points t),?_,outputs ht hmc hw hz,grid_inputs ht hm⟩
  exact (show (square M).Nonempty from ⟨(0,0),mem_square.mpr ⟨hm,hm⟩⟩).image _

end Projections.Frame
