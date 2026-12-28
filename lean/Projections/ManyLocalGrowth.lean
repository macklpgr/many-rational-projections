import Projections.ManyLocalLink

/-! Each enlargement costs a fixed amount on the logarithmic scale.
The reference R stays the same throughout. -/

namespace Projections.ManyLocal
open Finset Real
open Projections.Local (sz sz_pos sz_inj sz_nonneg sz_mono sz_union sz_sdiff sz_fiber sum_const_sz popular)
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [Module ℚ G] [DecidableEq G]
variable {D : Finset (Option ℚ)} {E F : Finset (G × G)} {U A R : Finset G}

variable {N : ℕ} {n M d B : ℝ}

structure Setup (D : Finset (Option ℚ)) (E : Finset (G × G)) (U : Finset G)
    (N : ℕ) (n M d : ℝ) : Prop where
  cap : Cap D E N
  nonempty : E.Nonempty
  pos : 0 < (N : ℝ)
  size : (N : ℝ) ≤ n
  room : sz U ≤ n
  links : sz D.offDiag ≤ M
  large : 1 ≤ M
  pairs : log M ≤ 2*d
  scale : 1 ≤ d
  cost : 2*log n - log (sz E) ≤ 3*d
  active : ∀ A ⊆ U, sz E * sz A ≤ 2*n*(sz (inside D E U) - sz (inside D E (U \ A)))

structure Reference (E F : Finset (G × G)) (U R : Finset G) (n d B : ℝ) : Prop where
  coeff : 0 ≤ B
  sub : F ⊆ E
  coords : F ⊆ R ×ˢ R
  within : R ⊆ U
  marks : F.Nonempty
  values : R.Nonempty
  lower : 2 * log n - B*d ≤ log (sz F)
  large : log n - B*d ≤ log (sz R)
  plus : log (sz (R+R)) ≤ log n + B*d
  minus : log (sz (R-R)) ≤ log n + B*d

lemma sum_log (h : 1 ≤ M) : log (1+M) ≤ log M + 1 := by
  have hp : 0 < M := by linarith
  have hl := log_le_log (by positivity) (show 1+M ≤ 2*M by linarith)
  rw [log_mul (by norm_num) hp.ne'] at hl
  linarith only [hl,log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

lemma Setup.threshold (s : Setup D E U N n M d) (h : Reference E F U R n d B)
    (ha : R ⊆ A) :
    ∃ q : ℝ, 0 < q ∧ 4*n^2*M*q = sz E * sz A ∧ log n - (B+8)*d ≤ log q := by
  have hn := s.pos.trans_le s.size
  have hm := zero_lt_one.trans_le s.large
  have he := sz_pos.mpr s.nonempty
  have hp := sz_pos.mpr (h.values.mono ha)
  let q := sz E * sz A / (4*n^2*M)
  refine ⟨q,by unfold q; positivity, mul_div_cancel₀ _ (by positivity),?_⟩
  unfold q
  rw [log_div (by positivity) (by positivity), log_mul he.ne' hp.ne',
    log_mul (by positivity) hm.ne',log_mul (by norm_num) (by positivity), log_pow]
  norm_num only [Nat.cast_ofNat]
  have hh := h.large.trans (log_le_log (sz_pos.mpr h.values) (sz_mono ha))
  linarith only [s.cost,s.pairs,s.scale,hh,log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]

lemma Setup.one_link (s : Setup D E U N n M d) (h : Reference E F U R n d B)
    (ha : R ⊆ A) {C : ℝ} (hc : log (sz (A-R)) ≤ log n + C*d)
    {q : ℝ} (hq : 0 < q) (hql : log n - (B+8)*d ≤ log q)
    (i : Link) (hi : i ∈ D.offDiag) :
    sz (high E U A q i - R) ≤ exp (log n + (C+4*B+8)*d) := by
  rcases eq_or_lt_of_le (sz_nonneg (high E U A q i - R)) with hx | hx
  · exact hx.symm.trans_le (exp_pos _).le
  have he := sz_pos.mpr h.marks
  have h₁ := log_le_log (mul_pos (mul_pos hx hq) he) (pair_cost s.cap h.sub h.coords hi U A q)
  have h₂ := sz_pos.mpr ((h.values.mono ha).sub h.values)
  have h₃ := sz_pos.mpr (h.values.add h.values)
  have hm := s.pos.trans_le (le_max_left _ (sz (R-R)))
  rw [log_mul (by positivity) he.ne',log_mul hx.ne' hq.ne',
    log_mul s.pos.ne' (by positivity),log_mul (by positivity) hm.ne',
    log_mul h₂.ne' h₃.ne'] at h₁
  have hN := log_le_log s.pos s.size
  have hM : log (max (N:ℝ) (sz (R-R))) ≤ log n + B*d := by
    rcases le_total (N:ℝ) (sz (R-R)) with hh|hh
    · rw [max_eq_right hh]
      exact h.minus
    · rw [max_eq_left hh]
      exact hN.trans (le_add_of_nonneg_right
        (mul_nonneg h.coeff (zero_le_one.trans s.scale)))
  exact (log_le_iff_le_exp hx).mp (by linarith only [h₁,h.lower,h.plus,hN,hM,hc,hql])

lemma step_diff {q : ℝ} {z : ℝ} (hz : sz (A-R) ≤ z)
    (h : ∀ i ∈ D.offDiag, sz (high E U A q i - R) ≤ z) :
    sz (step D E U A q - R) ≤ (1+sz D.offDiag)*z := by
  have hs : step D E U A q - R ⊆ (A-R) ∪
      D.offDiag.biUnion (fun i => high E U A q i - R) := by
    intro x hx
    obtain ⟨b,hb,t,ht,rfl⟩ := mem_sub.mp hx
    rcases mem_union.mp hb with ha | hh
    · exact mem_union_left _ (mem_sub.mpr ⟨b,ha,t,ht,rfl⟩)
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hh
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_sub.mpr ⟨b,hb,t,ht,rfl⟩⟩)
  rw [add_mul,one_mul]
  exact (sz_mono hs).trans <| (sz_union _ _).trans
    (add_le_add hz (sz_bi _ _ h))

/-- Simultaneous enlargement with a fixed cost for all input directions. -/
theorem Setup.expand (s : Setup D E U N n M d) (h : Reference E F U R n d B)
    (ha : R ⊆ A) (hau : A ⊆ U) {C : ℝ} (hc : log (sz (A-R)) ≤ log n + C*d) :
    ∃ S, A ⊆ S ∧ S ⊆ U ∧ sz E * sz A ≤ 4*n*sz (inside D E S) ∧
      log (sz (S-R)) ≤ log n + (C+4*B+11)*d := by
  obtain ⟨q,hq,he,hl⟩ := s.threshold h ha
  have hn := s.pos.trans_le s.size
  let S := step D E U A q
  have has : A ⊆ S := subset_union_left
  refine ⟨S,has,step_subset hau D E q,step_mass hn s.room s.links hq he (s.active A hau),?_⟩
  have hp := sz_pos.mpr ((h.values.mono (ha.trans has)).sub h.values)
  have hd := zero_le_one.trans s.scale
  have hz : sz (A-R) ≤ exp (log n + (C+4*B+8)*d) := by
    apply (log_le_iff_le_exp (sz_pos.mpr ((h.values.mono ha).sub h.values))).mp
    linarith only [hc,mul_nonneg h.coeff hd,hd]
  have hu := (step_diff hz (s.one_link h ha hc hq hl)).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right s.links 1) (exp_pos _).le)
  have ht := log_le_log hp hu
  rw [log_mul (by have := s.large; positivity) (exp_pos _).ne',log_exp] at ht
  linarith only [ht,sum_log s.large,s.pairs,s.scale]

end
end Projections.ManyLocal
