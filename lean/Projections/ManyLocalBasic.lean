import Projections.Local

/-! Finite families of rational projections and selection of an active set. -/

namespace Projections.ManyLocal
open Finset Real
open Projections.Local (sz sz_pos sz_inj sz_nonneg sz_mono sz_union sz_sdiff sz_fiber sum_const_sz popular)
open scoped Pointwise
noncomputable section

lemma sz_prod {α β : Type*} (A : Finset α) (B : Finset β) :
    sz (A ×ˢ B) = sz A * sz B := by simp [sz,card_product]

lemma sz_bi {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    {z : ℝ} (h : ∀ i ∈ s, sz (f i) ≤ z) : sz (s.biUnion f) ≤ sz s * z := by
  rw [← sum_const_sz]
  refine le_trans ?_ (sum_le_sum h)
  unfold sz
  exact_mod_cast card_biUnion_le

lemma sz_off {α : Type*} [DecidableEq α] (s : Finset α) : sz s.offDiag ≤ (sz s)^2 := by
  rw [sq, ← sz_prod]
  exact sz_mono fun p hp => mem_product.mpr
    ⟨(mem_offDiag.mp hp).1, (mem_offDiag.mp hp).2.1⟩

def dirs {k : ℕ} (r : Fin k → ℚ) : Finset (Option ℚ) :=
  insert none (insert (some 0) (insert (some 1) (univ.image fun i => some (r i))))

lemma dirs_card {k : ℕ} (r : Fin k → ℚ) : (dirs r).card ≤ k+3 := by
  have h : (univ.image fun i => some (r i)).card ≤ k := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_image_le (s := (univ : Finset (Fin k))) (f := fun i => some (r i)))
  unfold dirs
  iterate 3
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact h

variable {G : Type*} [AddCommGroup G] [Module ℚ G] [DecidableEq G]
variable {D : Finset (Option ℚ)} {E F : Finset (G × G)} {U A R : Finset G}

def proj : Option ℚ → G × G → G
  | none, p => p.2
  | some r, p => p.1 + r • p.2

omit [DecidableEq G] in
lemma proj_inj {i j : Option ℚ} (hij : i ≠ j) {p t : G × G}
    (hi : proj i p = proj i t) (hj : proj j p = proj j t) : p = t := by
  cases i with
  | none =>
    cases j with
    | none => exact False.elim (hij rfl)
    | some s =>
      change p.2 = t.2 at hi
      change p.1 + s • p.2 = t.1 + s • t.2 at hj
      rw [hi] at hj
      exact Prod.ext (add_right_cancel hj) hi
  | some r =>
    change p.1 + r • p.2 = t.1 + r • t.2 at hi
    cases j with
    | none =>
      change p.2 = t.2 at hj
      rw [hj] at hi
      exact Prod.ext (add_right_cancel hi) hj
    | some s =>
      change p.1 + s • p.2 = t.1 + s • t.2 at hj
      have h0 : r-s ≠ 0 := sub_ne_zero.mpr fun e => hij (congrArg some e)
      have hy : p.2 = t.2 := by
        apply smul_right_injective G h0
        simpa only [sub_smul,add_sub_add_left_eq_sub] using congrArg₂ (· - ·) hi hj
      rw [hy] at hi
      exact Prod.ext (add_right_cancel hi) hy

structure Cap (D : Finset (Option ℚ)) (E : Finset (G × G)) (N : ℕ) : Prop where
  inf : none ∈ D
  zero : some 0 ∈ D
  one : some 1 ∈ D
  size : ∀ i ∈ D, (E.image (proj i)).card ≤ N

variable {N : ℕ}

lemma Cap.mono (h : Cap D E N) (hf : F ⊆ E) : Cap D F N :=
  ⟨h.inf,h.zero,h.one,fun i hi => (card_le_card (image_subset_image hf)).trans (h.size i hi)⟩

lemma Cap.x (h : Cap D E N) : (E.image Prod.fst).card ≤ N := by
  have hex : proj (G:=G) (some 0) = Prod.fst := funext fun p => by simp [proj]
  simpa only [hex] using h.size _ h.zero

lemma Cap.y (h : Cap D E N) : (E.image Prod.snd).card ≤ N := h.size _ h.inf

lemma Cap.sum (h : Cap D E N) : (E.image fun p => p.1 + p.2).card ≤ N := by
  have hex : proj (G:=G) (some 1) = fun p => p.1+p.2 := funext fun p => by simp [proj]
  simpa only [hex] using h.size _ h.one

lemma Cap.local_colors (h : Cap D E N) : (Local.colors E).card ≤ 3*N := by
  have hz : (E.image fun p => -(p.1 + p.2)).card ≤ N := by
    rw [show (fun p : G × G => -(p.1+p.2)) = Neg.neg ∘ (fun p => p.1+p.2) from rfl,
      ← image_image]
    exact card_image_le.trans h.sum
  unfold Local.colors
  refine (card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add h.x h.y)) hz).trans ?_)
  omega

def colors (D : Finset (Option ℚ)) (E : Finset (G × G)) : Finset G :=
  D.biUnion fun i => E.image (proj i)

def inside (D : Finset (Option ℚ)) (E : Finset (G × G)) (U : Finset G) :=
  E.filter fun p => ∀ i ∈ D, proj i p ∈ U

lemma inside_subset (D : Finset (Option ℚ)) (E : Finset (G × G)) (U : Finset G) :
    inside D E U ⊆ E := filter_subset _ _

lemma inside_full (D : Finset (Option ℚ)) (E : Finset (G × G)) :
    inside D E (colors D E) = E :=
  Subset.antisymm (inside_subset ..) fun _ hp => mem_filter.mpr ⟨hp,fun i hi =>
    mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hp⟩⟩

lemma Cap.all_card (h : Cap D E N) : (colors D E).card ≤ D.card*N := by
  refine card_biUnion_le.trans ((sum_le_sum h.size).trans_eq ?_)
  rw [sum_const,smul_eq_mul]

/-- Every subset of the selected cover meets a proportional number of marks. -/
theorem active {n : ℝ} (hn : 0 < n) (h : sz (colors D E) ≤ n) :
    ∃ U ⊆ colors D E, sz E ≤ 2 * sz (inside D E U) ∧
      ∀ A ⊆ U, sz E * sz A ≤ 2*n * (sz (inside D E U) - sz (inside D E (U \ A))) := by
  let score := fun U => 2*n*sz (inside D E U) - sz E * sz U
  obtain ⟨U,hu,hh⟩ := (colors D E).powerset.exists_max_image score (powerset_nonempty _)
  have hU := mem_powerset.mp hu
  refine ⟨U,hU,?_,?_⟩
  · have hs := hh _ (mem_powerset.mpr (Subset.refl _))
    unfold score at hs
    rw [inside_full] at hs
    apply le_of_mul_le_mul_left _ hn
    linarith only [hs,mul_le_mul_of_nonneg_left h (sz_nonneg E),
      mul_nonneg (sz_nonneg E) (sz_nonneg U)]
  intro A ha
  have hs := hh (U \ A) (mem_powerset.mpr (sdiff_subset.trans hU))
  unfold score at hs
  rw [sz_sdiff ha] at hs
  linarith only [hs]

end
end Projections.ManyLocal
