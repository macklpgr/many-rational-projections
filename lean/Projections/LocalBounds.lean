import Projections.LocalSeed
import Projections.LocalExpand

/-! The logarithmic bounds for one enlargement and for boundedly many
enlargements. The number of stages depends only on the allowed error. -/

namespace Projections.Local
open Finset Real
open scoped Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma log_plus {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : log x ≤ z) (h2 : log y ≤ z) : log (x+y) ≤ z+1 := by
  have hm : 0 < max x y := hx.trans_le (le_max_left _ _)
  have hs := log_le_log (add_pos hx hy) (show x+y ≤ 2*max x y by
    linarith only [le_max_left x y,le_max_right x y])
  rw [log_mul (by norm_num) hm.ne'] at hs
  have hl : log (max x y) ≤ z := by
    rcases le_total x y with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  linarith only [hs,hl,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

private lemma doubled {A : Finset G} (ha : A.Nonempty) :
    log (sz (A+A)) + log (sz A) ≤ 2 * log (sz (A-A)) := by
  have h := log_le_log (mul_pos (sz_pos.mpr (ha.add ha)) (sz_pos.mpr ha)) (sz_add_le_sq ha)
  rw [log_mul (sz_pos.mpr (ha.add ha)).ne' (sz_pos.mpr ha).ne', log_pow] at h
  norm_num at h
  exact h

private lemma ruzsa {A S : Finset G} (ha : A.Nonempty) (hs : S.Nonempty) :
    log (sz (S-S)) + log (sz A) ≤ 2 * log (sz (S+A)) := by
  have h := log_le_log (mul_pos (sz_pos.mpr (hs.sub hs)) (sz_pos.mpr ha)) (sz_ruzsa S A)
  rw [log_mul (sz_pos.mpr (hs.sub hs)).ne' (sz_pos.mpr ha).ne', log_pow] at h
  norm_num at h
  exact h

private lemma growth {A S : Finset G} {n p d C : ℝ}
    (ha : A.Nonempty) (has : A ⊆ S) (hn : 0 < n) (hp : 0 < p)
    (hlp : -2*d ≤ log p) (hd : 65536 ≤ d) (hc : 0 ≤ C)
    (hla : log n - 3*d ≤ log (sz A)) (hld : log (sz (A-A)) ≤ log n + C*d)
    (hcost : sz (S+A) * (p*sz A/12) ≤ (n+sz (A+A))*sz (A-A)) :
    log (sz (S-S)) ≤ log n + (12*C+50)*d ∧
    log (sz (S+S)) ≤ log n + (12*C+50)*d := by
  have hs := ha.mono has
  have hpa := sz_pos.mpr ha
  have hpsa := sz_pos.mpr (hs.add ha)
  have hpaa := sz_pos.mpr (ha.add ha)
  have hpdd := sz_pos.mpr (ha.sub ha)
  have hcd := mul_nonneg hc (show 0 ≤ d by linarith only [hd])
  have hl := log_le_log (show 0 < sz (S+A) * (p*sz A/12) by positivity) hcost
  rw [log_mul hpsa.ne' (by positivity), log_div (by positivity) (by norm_num),
      log_mul hp.ne' hpa.ne', log_mul (by positivity) hpdd.ne'] at hl
  have hs' := log_plus hn hpaa (z := log n+(2*C+3)*d)
    (by linarith only [hcd,hd]) (by linarith only [hla,hld,doubled ha])
  have hx : log (sz (S+A)) ≤ log n + (3*C+10)*d := by
    linarith only [hl, hs', hld, hla, hlp, hd,
      log_le_sub_one_of_pos (show (0:ℝ) < 12 by norm_num)]
  have hy := ruzsa ha hs
  have hz := log_le_log hpa (sz_mono has)
  constructor
  · linarith only [hx,hy,hla,hcd,hd]
  · linarith only [hx,hy,hz,hla,doubled hs,hd]

private def budget : ℕ → ℝ → ℝ
  | 0, C => C
  | t+1, C => budget t (12*C+50)

private lemma budget_ge (t : ℕ) {C : ℝ} (hc : 0 ≤ C) : C ≤ budget t C := by
  induction t generalizing C with
  | zero => exact le_rfl
  | succ t ih =>
    rw [budget]
    exact le_trans (show C ≤ 12*C+50 by linarith only [hc]) (ih (by positivity))

private lemma iterate_growth {E : Finset (G × G)} {U : Finset G} {n p d ε : ℝ}
    (hn : 0 < n) (hu : sz U ≤ n) (hp : 0 < p) (hp' : p ≤ 1)
    (hlp : -2*d ≤ log p) (hd : 65536 ≤ d) (he' : 128 ≤ ε*d)
    (hm : 2*p*n^2 ≤ sz E) (hlE : 2*log n - log (sz E) ≤ 2*d)
    (hact : ∀ A ⊆ U, sz E * sz A ≤ 2*n*(sz (inside E U) - sz (inside E (U \ A))))
    (t : ℕ) {A : Finset G} {C : ℝ} (hc : 0 ≤ C) (ha : A.Nonempty) (hau : A ⊆ U)
    (hla : log n - 3*d ≤ log (sz A)) (hld : log (sz (A-A)) ≤ log n + C*d)
    (hroom : log n < log (sz A) + (t:ℝ)*(ε*d/4)) :
    ∃ S ⊆ U, (inside E S).Nonempty ∧
      2*log (sz S) - log (sz (inside E S)) ≤ 2*log n - log (sz E) + ε*d/2 ∧
      2*log n - 6*d ≤ log (sz (inside E S)) ∧
      log (sz (S+S)) ≤ log n + budget t C*d ∧
      log (sz (S-S)) ≤ log n + budget t C*d := by
  have hd0 : 0 < d := by linarith only [hd]
  induction t generalizing A C with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hroom
    exact False.elim ((not_lt.mpr (log_le_log (sz_pos.mpr ha)
      ((sz_mono hau).trans hu))) hroom)
  | succ t ih =>
    obtain ⟨S,has,hsu,hf,hcost⟩ := expand hn hu hp hp' hm hau (hact A hau)
    have ⟨hminus,hplus⟩ := growth ha has hn hp hlp hd hc hla hld hcost
    have hs := ha.mono has
    rw [budget]
    by_cases hstop : log (sz S) ≤ log (sz A) + ε*d/4
    · have hE := lt_of_lt_of_le (show 0 < 2*p*n^2 by positivity) hm
      have hf0 : 0 < sz (inside E S) :=
        pos_of_mul_pos_right ((mul_pos hE (sz_pos.mpr ha)).trans_le hf) (by positivity)
      have hlog := log_le_log (mul_pos hE (sz_pos.mpr ha)) hf
      rw [log_mul hE.ne' (sz_pos.mpr ha).ne', log_mul (by positivity) hf0.ne',
        log_mul (by norm_num) hn.ne'] at hlog
      have h4 := log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
      have hbd := mul_le_mul_of_nonneg_right
        (budget_ge t (show 0 ≤ 12*C+50 by positivity)) hd0.le
      refine ⟨S,hsu,sz_pos.mp hf0,?_,?_,?_,?_⟩
      · have hls := log_le_log (sz_pos.mpr hs) ((sz_mono hsu).trans hu)
        linarith only [hls,hstop,hlog,h4,he']
      · linarith only [hlog,hlE,hla,h4,hd]
      · linarith only [hplus,hbd]
      · linarith only [hminus,hbd]
    · refine ih (by positivity) hs hsu
        (hla.trans (log_le_log (sz_pos.mpr ha) (sz_mono has))) hminus ?_
      rw [Nat.cast_succ] at hroom
      linarith only [hroom, lt_of_not_ge hstop]

universe u

theorem localized_bound (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (G : Type u) [AddCommGroup G] [DecidableEq G] (E : Finset (G × G)) (n p d : ℝ),
      0 < n → sz (colors E) ≤ n → 0 < p → p ≤ 1 → -2*d ≤ log p →
      65536 ≤ d → 128 ≤ ε*d → 2*p*n^2 ≤ sz E → 2*log n - log (sz E) ≤ 2*d →
      ∃ S ⊆ colors E, (inside E S).Nonempty ∧
        2*log (sz S) - log (sz (inside E S)) ≤ 2*log n - log (sz E) + ε*d/2 ∧
        2*log n - 6*d ≤ log (sz (inside E S)) ∧
        log (sz (S+S)) ≤ log n + B*d ∧ log (sz (S-S)) ≤ log n + B*d := by
  obtain ⟨t,ht⟩ := exists_nat_gt (12/ε)
  refine ⟨budget t 15, lt_of_lt_of_le (by norm_num : (0:ℝ) < 15)
    (budget_ge _ (by norm_num)),?_⟩
  intro G _ _ E n p d hn hu hp hp' hlp hd he' hm hlE
  obtain ⟨U,hus,hm',hact⟩ := active hn hu
  have hu' := (sz_mono hus).trans hu
  obtain ⟨A,hau,ha,hdiff⟩ := seed (inside_colors E U) hn hu' hp hp'
    (by linarith only [hm,hm'])
  have ha0 := lt_of_lt_of_le (by positivity : 0 < p*n/4) ha
  have hA := sz_pos.mp ha0
  have hla : log n - 3*d ≤ log (sz A) := by
    have hl := log_le_log (by positivity) ha
    rw [log_div (by positivity) (by norm_num), log_mul hp.ne' hn.ne'] at hl
    linarith only [hl,hlp,hd,log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  have hld : log (sz (A-A)) ≤ log n + 15*d := by
    have hD := sz_pos.mpr (hA.sub hA)
    have hl := log_le_log (by positivity) hdiff
    rw [log_mul (by positivity) hD.ne',log_pow,log_mul (by norm_num) hn.ne'] at hl
    norm_num only [Nat.cast_ofNat] at hl
    linarith only [hl,hlp,hd,log_le_sub_one_of_pos (show (0:ℝ) < 65536 by norm_num)]
  have hr : log n < log (sz A) + (t:ℝ)*(ε*d/4) := by
    have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp ht)
      (show 0 < d by linarith only [hd])
    linarith only [h,hla]
  obtain ⟨S,hs,h⟩ := iterate_growth hn hu' hp hp' hlp hd he' hm hlE hact t
    (by norm_num : (0:ℝ) ≤ 15) hA hau hla hld hr
  exact ⟨S,hs.trans hus,h⟩

end
end Projections.Local
