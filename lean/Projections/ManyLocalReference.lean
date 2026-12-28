import Projections.ManyLocalIterate

/-! Obtain one fixed reference set from three directions. -/

namespace Projections.ManyLocal
open Finset Real
open Projections.Local (sz sz_pos sz_inj sz_nonneg sz_mono sz_union sz_sdiff sz_fiber sum_const_sz popular)
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [Module ℚ G] [DecidableEq G]
variable {D : Finset (Option ℚ)} {E F : Finset (G × G)} {U A R : Finset G}

variable {N : ℕ} {k : ℕ}

lemma cap_dirs (r : Fin k → ℚ)
    (hx : (E.image Prod.fst).card ≤ N) (hy : (E.image Prod.snd).card ≤ N)
    (hz : (E.image (fun p => p.1 + p.2)).card ≤ N)
    (hr : ∀ i, (E.image (fun p => p.1 + r i • p.2)).card ≤ N) :
    Cap (dirs r) E N := by
  refine ⟨by simp [dirs],by simp [dirs],by simp [dirs],?_⟩
  intro i hi
  simp only [dirs,mem_insert,mem_image,mem_univ,true_and] at hi
  rcases hi with rfl|rfl|rfl|⟨i,rfl⟩
  · exact hy
  · rw [show proj (G:=G) (some 0) = Prod.fst from funext fun p => by simp [proj]]
    exact hx
  · rw [show proj (G:=G) (some 1) = fun p => p.1+p.2 from funext fun p => by simp [proj]]
    exact hz
  · exact hr i

lemma all_colors (r : Fin k → ℚ) (p : G × G) (hp : p ∈ inside (dirs r) E U) :
    p.1 ∈ U ∧ p.2 ∈ U ∧ p.1+p.2 ∈ U ∧ ∀ i, p.1 + r i • p.2 ∈ U := by
  have h := (mem_filter.mp hp).2
  refine ⟨?_,h none (by simp [dirs]),?_,fun i => h (some (r i)) ?_⟩
  · simpa only [proj,zero_smul,add_zero] using h (some 0) (by simp [dirs])
  · simpa only [proj,one_smul] using h (some 1) (by simp [dirs])
  · simp [dirs]

universe u

/-- The constant controlling the reference is absolute. Only the lower
threshold on the scale must account for the number of directions. -/
theorem reference_uniform :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ (G : Type u) [AddCommGroup G] [Module ℚ G] [DecidableEq G]
      (D : Finset (Option ℚ)) (E : Finset (G × G)) (U : Finset G) (N : ℕ) (n d : ℝ),
      Cap D E N → 0 < N → E.Nonempty → sz E ≤ 2*sz (inside D E U) →
      B₀ ≤ d → 1 ≤ d → 2*log N - log (sz E) ≤ d →
      log N ≤ log n → log n ≤ log N + d →
      ∃ F R, Reference E F U R n d (2*B₀+2) := by
  obtain ⟨B₀,hB,loc⟩ := Local.localize_uniform.{u} 1 one_pos
  refine ⟨B₀,hB,?_⟩
  intro G _ _ _ D E U N n d cap hp he hmass hd h1 hdef hN hN'
  have hpos := sz_pos.mpr he
  have hu := pos_of_mul_pos_right (hpos.trans_le hmass) (by norm_num : (0:ℝ) ≤ 2)
  have hlog := log_le_log hpos hmass
  rw [log_mul (by norm_num) hu.ne'] at hlog
  have hcost : 2*log N - log (sz (inside D E U)) ≤ 2*d := by
    linarith only [hlog,hdef,h1,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hdc := cap.mono (inside_subset D E U)
  obtain ⟨F,T,hf,hF,hT,_,_,hl,hplus,hminus⟩ :=
    loc G (2*d) N (inside D E U) (by linarith only [hd,h1]) hp (sz_pos.mp hu)
      hdc.local_colors hcost
  let R := T ∩ U
  have hr : F ⊆ R ×ˢ R := by
    intro p hp
    have h0 := (mem_filter.mp (hf hp)).2
    have hx : p.1 ∈ U := by
      simpa only [proj,zero_smul,add_zero] using h0 _ cap.zero
    obtain ⟨hx',hy',_⟩ := Local.colors_sub.mp hT p hp
    exact mem_product.mpr ⟨mem_inter.mpr ⟨hx',hx⟩, mem_inter.mpr ⟨hy',h0 _ cap.inf⟩⟩
  have hR : R.Nonempty := by
    obtain ⟨p,hp⟩ := hF
    exact ⟨p.1,(mem_product.mp (hr hp)).1⟩
  have hrs : R ⊆ T := inter_subset_left
  have hlo : 2*log n - (2*B₀+2)*d ≤ log (sz F) := by
    unfold sz
    linarith only [hl,hN']
  refine ⟨F,R,⟨by positivity, hf.trans (inside_subset ..),hr,inter_subset_right,hF,hR,
    hlo,?_,?_,?_⟩⟩
  · have ha := log_le_log (sz_pos.mpr hF) (sz_mono hr)
    rw [sz_prod,log_mul (sz_pos.mpr hR).ne' (sz_pos.mpr hR).ne'] at ha
    linarith only [ha,hlo,h1, mul_nonneg hB.le (zero_le_one.trans h1)]
  · have hh := log_le_log (sz_pos.mpr (hR.add hR)) (sz_mono (add_subset_add hrs hrs))
    exact hh.trans <| le_trans hplus (by linarith only [hN,h1])
  · have hh := log_le_log (sz_pos.mpr (hR.sub hR)) (sz_mono (sub_subset_sub hrs hrs))
    exact hh.trans <| le_trans hminus (by linarith only [hN,h1])

end
end Projections.ManyLocal
