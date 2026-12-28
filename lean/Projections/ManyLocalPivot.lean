import Projections.ManyLocalBasic

/-! One-sided localization. Restrict the vertical coordinate to popular
values inside a small set. This preserves its joint density with every
other direction simultaneously, up to an additive constant in logarithms. -/

namespace Projections.ManyLocal.Pivot
open Finset Real
open Projections.Local (sz sz_pos sz_inj sz_nonneg sz_mono sz_union sz_sdiff sz_fiber sum_const_sz popular)
open scoped Pointwise
noncomputable section

section Trim
variable {α β : Type*} [DecidableEq β] (E : Finset α) (f : α → β) (N : ℕ)

def trim :=
  E.filter fun p => sz E ≤ 2*(N:ℝ)*sz (E.filter fun u => f u = f p)

lemma trim_sub : trim E f N ⊆ E := filter_subset _ _

lemma trim_high (b : β) (hb : b ∈ (trim E f N).image f) :
    sz E ≤ 2*(N:ℝ)*sz (E.filter fun u => f u = b) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  exact (mem_filter.mp hx).2

lemma trim_half [DecidableEq α] (hp : 0 < N) (h : (E.image f).card ≤ N) :
    sz E ≤ 2*sz (trim E f N) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hp
  let J := E \ trim E f N
  let q := sz E / (2*(N:ℝ))
  have hq : 0 ≤ q := div_nonneg (sz_nonneg _) (by positivity)
  have low (b : β) : sz (J.filter fun u => f u = b) ≤ q := by
    by_cases hem : (J.filter fun u => f u = b).Nonempty
    · obtain ⟨x,hx⟩ := hem
      obtain ⟨hm,rfl⟩ := mem_filter.mp hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hm
      have hs : sz (E.filter fun u => f u = f x) < q :=
        (lt_div_iff₀ (by positivity)).mpr (by
          rw [mul_comm]
          exact lt_of_not_ge fun h' => hn (mem_filter.mpr ⟨hx,h'⟩))
      exact (sz_mono (filter_subset_filter _ sdiff_subset)).trans hs.le
    rw [not_nonempty_iff_eq_empty.mp hem]
    simpa only [sz,card_empty,Nat.cast_zero] using hq
  have hu : sz J ≤ N*q := by
    rw [sz_fiber f (B:=E.image f)
      (fun _ hm => mem_image_of_mem _ (mem_sdiff.mp hm).1)]
    refine (sum_le_sum (fun b _ => low b)).trans ?_
    rw [sum_const_sz]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hq
  have he : (N:ℝ)*q = sz E/2 := by unfold q; field_simp
  unfold J at hu
  rw [sz_sdiff (trim_sub ..),he] at hu
  linarith only [hu]

end Trim

variable {G : Type*} [AddCommGroup G] [Module ℚ G] [DecidableEq G]
variable {D : Finset (Option ℚ)} {E F : Finset (G × G)} {A B : Finset G}
variable {N : ℕ}

omit [Module ℚ G] [AddCommGroup G] in
lemma pair_sub (E : Finset (G × G)) :
    E ⊆ E.image Prod.fst ×ˢ E.image Prod.snd :=
  fun _ hp => mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩

universe u

theorem select :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : Type u) [AddCommGroup G] [Module ℚ G] [DecidableEq G]
      (D : Finset (Option ℚ)) (E : Finset (G × G)) (N : ℕ) (d : ℝ),
      Cap D E N → 0 < N → E.Nonempty → C ≤ d → 2*log N - log (sz E) ≤ d →
      ∃ A, A.Nonempty ∧
        (∀ y ∈ A, sz E ≤ 2*(N:ℝ)*sz (E.filter fun p => p.2 = y)) ∧
        log N-C*d ≤ log (sz A) ∧
        log (sz (A+A)) ≤ log N+C*d ∧ log (sz (A-A)) ≤ log N+C*d := by
  obtain ⟨B,hB,loc⟩ := Local.localize_uniform.{u} 1 one_pos
  refine ⟨2*B+1,by linarith only [hB],?_⟩
  intro G _ _ _ D E N d cap hp he hd hdef
  let J := trim E Prod.snd N
  have hj : sz E ≤ 2*sz J := trim_half E Prod.snd N hp cap.y
  have hu := pos_of_mul_pos_right ((sz_pos.mpr he).trans_le hj) (by norm_num : (0:ℝ) ≤ 2)
  have hlog := log_le_log (sz_pos.mpr he) hj
  rw [log_mul (by norm_num) hu.ne'] at hlog
  have hcost : 2*log N - log (sz J) ≤ 2*d := by
    linarith only [hlog,hdef,hB,hd,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have cap' := cap.mono (trim_sub E Prod.snd N)
  obtain ⟨F,T,hf,hF,hT,_,_,hl,hplus,hminus⟩ :=
    loc G (2*d) N J (by linarith only [hd,hB]) hp (sz_pos.mp hu)
      cap'.local_colors hcost
  let A := F.image Prod.snd
  have ha : A.Nonempty := hF.image _
  have hat : A ⊆ T := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact (Local.colors_sub.mp hT _ hp).2.1
  refine ⟨A,ha,fun y hy => trim_high _ _ _ y (image_subset_image hf hy),?_,?_,?_⟩
  · have hx : sz (F.image Prod.fst) ≤ N := Nat.cast_le.mpr (cap'.mono hf).x
    have hprod := sz_mono (pair_sub F)
    rw [sz_prod] at hprod
    have hh := log_le_log (sz_pos.mpr hF)
      (hprod.trans (mul_le_mul_of_nonneg_right hx (sz_nonneg A)))
    rw [log_mul (Nat.cast_pos.mpr hp).ne' (sz_pos.mpr ha).ne'] at hh
    unfold sz at hh ⊢
    linarith only [hh,hl,hB,hd]
  · have hh := log_le_log (sz_pos.mpr (ha.add ha)) (sz_mono (add_subset_add hat hat))
    exact hh.trans <| le_trans hplus (by linarith only [hd,hB])
  · have hh := log_le_log (sz_pos.mpr (ha.sub ha)) (sz_mono (sub_subset_sub hat hat))
    exact hh.trans <| le_trans hminus (by linarith only [hd,hB])

end
end Projections.ManyLocal.Pivot
