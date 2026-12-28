import Projections.ManyStartRateStep
import Projections.ManyStartPivot
import Projections.WordRootBound

/-! A square-root error bound for every rational representation.
All constants are uniform in the degree. -/

noncomputable section
namespace Projections.Many
open Real Slopes Slopes.Total

namespace Start.Rate

/-- Use the trace-form estimate and the same pair of expansions as in WordRows. -/
theorem short_roots : ShortRoots := by
  intro v hv
  obtain ⟨C,hC,hC',h⟩ := WordRoot.bounded_roots v hv
  refine ⟨C,hC,hC'.trans (Nat.pow_le_pow_right hv (by omega)),?_⟩
  intro P R s D m hd hm hvm hr
  obtain ⟨p,q,hp,hq,hq',rfl⟩ := hr
  obtain ⟨a,f,hf,ha⟩ := expand_words hd hv hm hvm hp
  obtain ⟨b,g,hg,hb⟩ := expand_words hd hv hm hvm hq
  obtain ⟨H,hH,hE,hN,A,B,d,hd',hc,hA,hB,ra,rb⟩ :=
    h (word (m:=m) (letters R)) p q a b f g hf hg ha hb
  have he : d^v*p = d^v*q*(p/q) := by rw [mul_assoc,mul_div_cancel₀ _ hq']
  exact P.word_output (letters R) (mul_ne_zero (pow_ne_zero _ hd') hq')
    he hv A B hc hA hB ra rb

private lemma bits (k : ℕ) (hk : 0 < k) :
    ∃ b : ℕ, 0 < b ∧ 2*k ≤ 2^b ∧ (b:ℝ) ≤ 4*log (2*k) := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at h
    linarith only [h]
  have hl : log 2 ≤ log (2*k) :=
    log_le_log (by norm_num) (by linarith only [hp])
  have hq : 0 < log 2 := by linarith only [h₂]
  let b := ⌈log (2*k)/log 2⌉₊
  have hpos : 0 < log (2*k)/log 2 := div_pos (hq.trans_le hl) hq
  refine ⟨b,Nat.ceil_pos.mpr hpos,?_,?_⟩
  · have h : log (2*(k:ℝ)) ≤ log (2^b) := by
      rw [log_pow]
      exact (div_le_iff₀ hq).mp (Nat.le_ceil _)
    have hu := (log_le_log_iff (by positivity) (by positivity)).mp h
    exact_mod_cast hu
  · have h₁ : log (2*k)/log 2 ≤ 2*log (2*k) := by
      rw [div_le_iff₀ hq]
      linarith only [mul_le_mul_of_nonneg_right h₂ (hq.trans_le hl).le]
    have h₃ : (b:ℝ) < log (2*k)/log 2 + 1 := Nat.ceil_lt_add_one hpos.le
    linarith only [h₁,h₃,h₂,hl]

private lemma impossible {K e C U p : ℝ} (hK : 0 < K)
    (hC : 1 ≤ C) (he : 0 < e) (heK : 1 ≤ e*K) (hu : 0 < U)
    (ha : 0 < 1-(2*C+12)*e)
    (h : (K-C)*U ≤ (1-(2*C+12)*e+C*e)*p)
    (hp : p ≤ K * ((1+10*e)*U)) : False := by
  have hc := zero_lt_one.trans_le hC
  have hstep := h.trans (mul_le_mul_of_nonneg_left hp (add_pos ha (mul_pos hc he)).le)
  have hcoef : (1-(2*C+12)*e+C*e)*(1+10*e) ≤ 1-(C+2)*e := by
    linarith only [mul_nonneg hc.le (sq_nonneg e),sq_nonneg e]
  have hr : (1-(C+2)*e)*K < K-C := by
    linarith only [mul_le_mul_of_nonneg_left heK hc.le,heK]
  linarith only [hstep,mul_le_mul_of_nonneg_right hcoef (mul_pos hK hu).le,
    mul_lt_mul_of_pos_right hr hu]

/-- The rate in terms of an integer bit budget for the alphabet. -/
theorem finite :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : List ℚ) (s : ℚ) (D b : ℕ) (e : ℝ),
      0 < D → Ratio R s D → 0 < b → 2*(R.length+1) ≤ 2^b →
      0 < e → 1000000*(b:ℝ) ≤ e^2*((R.length+1:ℕ):ℝ) →
      1-C*e ≤ (2-SD R s)*(((R.length+1:ℕ):ℝ)*D) := by
  obtain ⟨C,hC,loc⟩ := Start.ratio_uniform
  refine ⟨2*C+12,by linarith only [hC],?_⟩
  intro R s D b e hd hratio hb hbits he h
  let k := R.length+1
  let K := (k:ℝ)*D
  have hk : 0 < k := Nat.succ_pos _
  have hK : 0 < K := by unfold K; positivity
  have hp := mul_nonneg (sub_nonneg.mpr (SD_le (two R s))) hK.le
  change _ ≤ (2-SD R s)*K
  by_contra! hbad
  have ha := hp.trans_lt hbad
  have hes : e ≤ 1/8 := by linarith only [ha,mul_le_mul_of_nonneg_right hC he.le]
  have heK : 1 ≤ e*K := by
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
    have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
    have hke : (k:ℝ) ≤ K := le_mul_of_one_le_right (by positivity) hd'
    have he₁ : e^2 ≤ e := by nlinarith only [hes,he]
    change _ ≤ e^2*(k:ℝ) at h
    linarith only [h,hb',mul_le_mul_of_nonneg_left hke he.le,
      mul_le_mul_of_nonneg_right he₁ (Nat.cast_nonneg (α:=ℝ) k)]
  have hc := zero_lt_one.trans_le hC
  have hCK : C ≤ K := by
    apply le_of_mul_le_mul_left _ he
    linarith only [ha,heK,he]
  have hα : 1-(2*C+12)*e ≤ 1 := sub_le_self _ (by positivity)
  obtain ⟨P,hU,hp⟩ := loc R s D _ e (by rw [← Nat.cast_succ]; exact hCK) hα he
    (by rw [← Nat.cast_succ]; exact hbad)
  rw [← Nat.cast_succ] at hp
  exact impossible hK hC he heK hU ha hp
    (diagonal short_roots hd hratio hb hbits he hes h P)

end Start.Rate

/-- Every bounded rational representation, including repeated or vanishing
input slopes, satisfies the same estimate for every positive degree. -/
theorem uniform_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : List ℚ) (s : ℚ) (D : ℕ), 0 < D → Ratio R s D →
      let k := (R.length:ℝ)+1
      1-C*√(log (2*k)/k) ≤ (2-SD R s)*(k*D) := by
  obtain ⟨C,hC,loc⟩ := Start.Rate.finite
  refine ⟨2000*C,by linarith only [hC],?_⟩
  intro R s D hd hratio k
  have hk : 1 ≤ k := by unfold k; simp
  have hl : 0 < log (2*k) := log_pos (by linarith only [hk])
  have hk' := zero_lt_one.trans_le hk
  let e := 2000*√(log (2*k)/k)
  obtain ⟨b,hb,hbits,hb'⟩ := Start.Rate.bits (R.length+1) (Nat.succ_pos _)
  rw [Nat.cast_succ] at hb'
  change _ ≤ 4*log (2*k) at hb'
  have h : 1000000*(b:ℝ) ≤ e^2*((R.length+1:ℕ):ℝ) := by
    rw [Nat.cast_succ]
    change _ ≤ e^2*k
    unfold e
    rw [mul_pow,sq_sqrt (by positivity),mul_assoc,div_mul_cancel₀ _ hk'.ne']
    linarith only [hb']
  have hw := loc R s D b e hd hratio hb hbits (by unfold e; positivity) h
  rw [Nat.cast_succ] at hw
  change 1-C*e ≤ (2-SD R s)*(k*D) at hw
  unfold e at hw
  linarith only [hw]

end Projections.Many
