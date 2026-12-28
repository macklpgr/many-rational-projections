import Projections.ManyLocalCost

/-! Choosing the two multipliers for a given pair of directions. -/

namespace Projections.ManyLocal
open Finset Real
open Projections.Local (sz sz_pos sz_inj sz_nonneg sz_mono sz_union sz_sdiff sz_fiber sum_const_sz popular)
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [Module ℚ G] [DecidableEq G]
variable {D : Finset (Option ℚ)} {E F : Finset (G × G)} {U A R : Finset G}

variable {N : ℕ}

private lemma vertical_bound (h : Cap D E N) (u : G → G) :
    sz (E.image (u ∘ Prod.snd)) ≤ N := by
  rw [← image_image]
  exact Nat.cast_le.mpr (card_image_le.trans h.y)

private lemma diagonal (h : F ⊆ R ×ˢ R) :
    sz (F.image (merge 1 (-1))) ≤ sz (R-R) := by
  apply sz_mono
  rintro _ hv
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
  obtain ⟨hx,hy⟩ := mem_product.mp (h hp)
  exact mem_sub.mpr ⟨_,hx,_,hy,by simp [merge,sub_eq_add_neg]⟩

private lemma direct (h : Cap D F N) {r : ℚ} (hr : some r ∈ D) :
    sz (F.image (merge 1 r)) ≤ N := by
  rw [show merge (G:=G) 1 r = proj (some r) from funext fun p => by simp [merge,proj]]
  exact Nat.cast_le.mpr (h.size _ hr)

/-- In the mixed cases, choose the maps in the natural order, or
swap the two coordinates of the reference marks. -/
theorem link_data {i : Link} (h : Cap D E N) (hF : F ⊆ E) (hR : F ⊆ R ×ˢ R)
    (hi : i ∈ D.offDiag) :
    ∃ f g : ℚ, f ≠ 0 ∧ g ≠ 0 ∧ sz (E.image (spill i f g)) ≤ N ∧
      ∃ J ⊆ R ×ˢ R, sz J = sz F ∧
        sz (J.image (merge f g)) ≤ max (N:ℝ) (sz (R-R)) := by
  obtain ⟨a,b⟩ := i
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hi
  have hcap := h.mono hF
  have sum : sz (E.image (fun p => p.1+p.2)) ≤ N := Nat.cast_le.mpr h.sum
  cases a with
  | none =>
    cases b with
    | none => exact False.elim (hne rfl)
    | some r =>
      by_cases hr : r = 0
      · subst r
        refine ⟨1,-1,one_ne_zero,by norm_num,?_,F,hR,rfl,
          (diagonal hR).trans (le_max_right _ _)⟩
        rwa [show spill (G:=G) (none,some 0) 1 (-1) = fun p => p.1+p.2 from
          funext fun p => by simp [spill,proj,add_comm]]
      refine ⟨r,1,hr,one_ne_zero,?_,F.image Prod.swap,?_,?_,?_⟩
      · have hsp : spill (G:=G) (none,some r) r 1 = Neg.neg ∘ Prod.fst := by
          funext p
          simp only [spill,proj,one_smul,Function.comp_apply]
          abel
        rw [hsp,← image_image]
        exact Nat.cast_le.mpr (card_image_le.trans h.x)
      · intro p hp
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨(mem_product.mp (hR hv)).2,(mem_product.mp (hR hv)).1⟩
      · unfold sz
        rw [card_image_of_injective _ Prod.swap_injective]
      · rw [image_image,show merge (G:=G) r 1 ∘ Prod.swap = merge 1 r from
          funext fun p => by simp [merge,add_comm]]
        exact (direct hcap hb).trans (le_max_left _ _)
  | some r =>
    cases b with
    | none =>
      by_cases hr : r = 0
      · subst r
        refine ⟨1,-1,one_ne_zero,by norm_num,?_,F,hR,rfl,
          (diagonal hR).trans (le_max_right _ _)⟩
        rwa [show spill (G:=G) (some 0,none) 1 (-1) = fun p => p.1+p.2 from
          funext fun p => by simp [spill,proj]]
      refine ⟨1,r,one_ne_zero,hr,?_,F,hR,rfl,(direct hcap ha).trans (le_max_left _ _)⟩
      rw [show spill (G:=G) (some r,none) 1 r = Prod.fst from
        funext fun p => by simp [spill,proj]]
      exact Nat.cast_le.mpr h.x
    | some s =>
      refine ⟨1,1,one_ne_zero,one_ne_zero,?_,F,hR,rfl,
        (direct hcap h.one).trans (le_max_left _ _)⟩
      rw [show spill (G:=G) (some r,some s) 1 1 =
          (fun x => (r-s) • x) ∘ Prod.snd from funext fun p => by
            simp only [spill,proj,one_smul,sub_smul,Function.comp_apply]
            abel]
      exact vertical_bound h _

theorem pair_cost {i : Link} (h : Cap D E N) (hF : F ⊆ E) (hR : F ⊆ R ×ˢ R)
    (hi : i ∈ D.offDiag) (U A : Finset G) (q : ℝ) :
    sz (high E U A q i - R) * q * sz F ≤
      N * (sz (A-R) * sz (R+R) * max (N:ℝ) (sz (R-R))) := by
  obtain ⟨f,g,hf,hg,hsp,J,hj,he,hm⟩ := link_data h hF hR hi
  have h₁ := high_cost (E:=E) (U:=U) (A:=A) (R:=R) (q:=q)
    (mem_offDiag.mp hi).2.2 hf hg
  have h₂ := reference_cost (f:=f) (g:=g) hj A
  rw [he] at h₂
  refine (mul_le_mul_of_nonneg_right h₁ (sz_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul hsp (h₂.trans
    (mul_le_mul_of_nonneg_left hm (mul_nonneg (sz_nonneg _) (sz_nonneg _))))
    (mul_nonneg (sz_nonneg _) (sz_nonneg _)) (Nat.cast_nonneg _)

end
end Projections.ManyLocal
