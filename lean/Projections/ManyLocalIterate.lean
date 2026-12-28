import Projections.ManyLocalGrowth

/-! Stop at a small enlargement and transfer the fixed-reference bounds
back to ordinary sums and differences. -/

namespace Projections.ManyLocal
open Finset Real
open Projections.Local (sz sz_pos sz_inj sz_nonneg sz_mono sz_union sz_sdiff sz_fiber sum_const_sz popular)
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [Module ℚ G] [DecidableEq G]
variable {D : Finset (Option ℚ)} {E F : Finset (G × G)} {U A R : Finset G}

variable {N : ℕ} {n M d B ε : ℝ}

def budget (B : ℝ) (t : ℕ) (C : ℝ) := C + (t:ℝ)*(4*B+11)

lemma budget_succ (B : ℝ) (t : ℕ) (C : ℝ) :
    budget B (t+1) C = budget B t (C+4*B+11) := by
  unfold budget
  push_cast
  ring

lemma budget_ge {B : ℝ} (h : 0 ≤ B) (t : ℕ) (C : ℝ) : C ≤ budget B t C :=
  le_add_of_nonneg_right (by positivity)

omit [Module ℚ G] in
lemma Reference.control (h : Reference E F U R n d B) {S : Finset G}
    (hs : R ⊆ S) {C : ℝ} (hc : log (sz (S-R)) ≤ log n + C*d) (hd : 0 ≤ d)
    (hC : 0 ≤ C) :
    log (sz (S+S)) ≤ log n + (4*C+3*B)*d ∧
    log (sz (S-S)) ≤ log n + (4*C+3*B)*d := by
  have hn := h.values.mono hs
  have hp := sz_pos.mpr h.values
  have hdif := sz_pos.mpr (hn.sub hn)
  have hsub : sz (S-S) * sz R ≤ sz (S-R) * sz (S-R) := by
    unfold sz
    exact_mod_cast ruzsa_triangle_inequality_sub_sub_sub S R S
  have hl := log_le_log (mul_pos hdif hp) hsub
  have hsr := (sz_pos.mpr (hn.sub h.values)).ne'
  rw [log_mul hdif.ne' hp.ne',log_mul hsr hsr] at hl
  have hj := log_le_log (mul_pos (sz_pos.mpr (hn.add hn)) (sz_pos.mpr hn))
    (Local.sz_add_le_sq hn)
  rw [log_mul (sz_pos.mpr (hn.add hn)).ne' (sz_pos.mpr hn).ne',log_pow] at hj
  norm_num only [Nat.cast_ofNat] at hj
  constructor
  · linarith only [hl,hj,h.large,hc,log_le_log hp (sz_mono hs)]
  · linarith only [hl,h.large,hc,mul_nonneg hC hd,mul_nonneg h.coeff hd]

private lemma stopped (s : Setup D E U N n M d) (h : Reference E F U R n d B)
    (ha : R ⊆ A) {S : Finset G} (has : A ⊆ S) (hsu : S ⊆ U)
    (hf : sz E * sz A ≤ 4*n*sz (inside D E S))
    (hstop : log (sz S) ≤ log (sz A) + ε*d/4) (he : 12 ≤ ε*d) :
    (inside D E S).Nonempty ∧
    2*log (sz S) - log (sz (inside D E S)) ≤ 2*log n - log (sz E) + ε*d/2 ∧
    2*log n - (B+6)*d ≤ log (sz (inside D E S)) := by
  have hn := s.pos.trans_le s.size
  have hA := h.values.mono ha
  have hE := sz_pos.mpr s.nonempty
  have hprod := mul_pos hE (sz_pos.mpr hA)
  have hf0 : 0 < sz (inside D E S) := pos_of_mul_pos_right (hprod.trans_le hf) (by positivity)
  have hu := log_le_log (sz_pos.mpr (hA.mono has)) ((sz_mono hsu).trans s.room)
  have hlog := log_le_log hprod hf
  rw [log_mul hE.ne' (sz_pos.mpr hA).ne',log_mul (by positivity) hf0.ne',
      log_mul (by norm_num) hn.ne'] at hlog
  have h4 := log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
  have hlA := h.large.trans (log_le_log (sz_pos.mpr h.values) (sz_mono ha))
  exact ⟨sz_pos.mp hf0,by linarith only [hu,hstop,hlog,h4,he],
    by linarith only [hlA,s.cost,hlog,h4,s.scale]⟩

theorem Setup.iterate (s : Setup D E U N n M d) (h : Reference E F U R n d B)
    (he : 12 ≤ ε*d) (t : ℕ) (ha : R ⊆ A) (hau : A ⊆ U)
    {C : ℝ} (hc : log (sz (A-R)) ≤ log n + C*d)
    (hroom : log n < log (sz A) + (t:ℝ)*(ε*d/4)) :
    ∃ S ⊆ U, R ⊆ S ∧ (inside D E S).Nonempty ∧
      2*log (sz S) - log (sz (inside D E S)) ≤ 2*log n - log (sz E) + ε*d/2 ∧
      2*log n - (B+6)*d ≤ log (sz (inside D E S)) ∧
      log (sz (S-R)) ≤ log n + budget B t C*d := by
  induction t generalizing A C with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hroom
    exact False.elim ((not_lt_of_ge (log_le_log (sz_pos.mpr (h.values.mono ha))
      ((sz_mono hau).trans s.room))) hroom)
  | succ t ih =>
    obtain ⟨S,has,hsu,hf,hcost⟩ := s.expand h ha hau hc
    rw [budget_succ]
    by_cases hstop : log (sz S) ≤ log (sz A) + ε*d/4
    · obtain ⟨hf0,hdef,hlo⟩ := stopped s h ha has hsu hf hstop he
      exact ⟨S,hsu,ha.trans has,hf0,hdef,hlo,hcost.trans
        (add_le_add_right (mul_le_mul_of_nonneg_right (budget_ge h.coeff _ _)
          (zero_le_one.trans s.scale)) _)⟩
    · refine ih (ha.trans has) hsu hcost ?_
      rw [Nat.cast_succ] at hroom
      linarith only [hroom,lt_of_not_ge hstop]

theorem Setup.finish (s : Setup D E U N n M d) (h : Reference E F U R n d B)
    (he : 12 ≤ ε*d) (t : ℕ) (ht : 4*B < t*ε) :
    ∃ S ⊆ U, (inside D E S).Nonempty ∧
      2*log (sz S) - log (sz (inside D E S)) ≤ 2*log n - log (sz E) + ε*d/2 ∧
      2*log n - (B+6)*d ≤ log (sz (inside D E S)) ∧
      log (sz (S+S)) ≤ log n + (4*budget B t B+3*B)*d ∧
      log (sz (S-S)) ≤ log n + (4*budget B t B+3*B)*d := by
  have hd := zero_lt_one.trans_le s.scale
  have hr : log n < log (sz R) + (t:ℝ)*(ε*d/4) := by
    linarith only [h.large,mul_lt_mul_of_pos_right ht hd]
  obtain ⟨S,hs,hR,hf,hdef,hlo,hC⟩ :=
    s.iterate h he t (Subset.refl R) h.within h.minus hr
  exact ⟨S,hs,hf,hdef,hlo,h.control hR hC hd.le (h.coeff.trans (budget_ge h.coeff _ _))⟩

end
end Projections.ManyLocal
