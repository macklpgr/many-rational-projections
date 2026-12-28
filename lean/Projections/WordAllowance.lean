import Projections.WordScale

/-! # Numerical margins, uniform in the degree -/
noncomputable section
namespace Projections.Many

structure Allowance (k D u m v : ℕ) (e t : ℝ) : Prop where
  large : 1 ≤ e*((k:ℝ)*D)*t
  doubling : (u:ℝ)*(2/t) ≤ e*((k:ℝ)*D)
  step : (u:ℝ)*(2/t) + ((m:ℝ)-1)*((k:ℝ)*(1+4*e)+2/t) ≤ e*((k:ℝ)*D)
  final : (2/t)/2 + (v:ℝ)*(2*(u:ℝ)*(2/t)+(m:ℝ)*((k:ℝ)*(1+4*e)+2/t))
      ≤ (1+10*e)*((k:ℝ)*D)

private lemma allowance_real {b k D m v u e t : ℝ}
    (hb : 1 ≤ b) (hk : 0 < k) (hd : 1 ≤ D) (hv : 1 ≤ v)
    (he : 0 < e) (he' : e ≤ 1/4) (ht : 0 < t)
    (hu : u = 4*b*D)
    (hs : 100*v*b*(2/t) ≤ e*k)
    (hm : m-1 ≤ e*D/8) (hv' : v*m ≤ (1+e)*D) :
    1 ≤ e*(k*D)*t ∧ u*(2/t) ≤ e*(k*D) ∧
    u*(2/t) + (m-1)*(k*(1+4*e)+2/t) ≤ e*(k*D) ∧
    (2/t)/2 + v*(2*u*(2/t)+m*(k*(1+4*e)+2/t)) ≤ (1+10*e)*(k*D) := by
  have hp : 0 < D := zero_lt_one.trans_le hd
  have h1 : 0 < v := zero_lt_one.trans_le hv
  have h2 : 0 < b := zero_lt_one.trans_le hb
  have hB : 0 < 2/t := by positivity
  have h3 : 2/t ≤ 100*v*b*(2/t) := le_mul_of_one_le_left hB.le
    (one_le_mul_of_one_le_of_one_le (by linarith only [hv]) hb)
  have h4 : 2/t ≤ e*k := h3.trans hs
  have h5 : 2/t ≤ e*(k*D) := by
    rw [← mul_assoc]
    exact h4.trans (le_mul_of_one_le_right (by positivity) hd)
  have h6 := mul_le_mul_of_nonneg_right hs hp.le
  have h7 := le_mul_of_one_le_left (by positivity : 0 ≤ b*D*(2/t)) hv
  have h8 : k*(1+4*e)+2/t ≤ k*(1+5*e) := by linarith only [h4]
  have h9 : k*(1+5*e) ≤ 3*k := by linarith only [mul_le_mul_of_nonneg_left he' hk.le,hk]
  have h10 : (1+e)*(1+5*e) ≤ 1+8*e := by nlinarith only [he,he']
  subst u
  refine ⟨by linarith only [(div_le_iff₀ ht).mp h5],?_,?_,?_⟩
  · linarith only [h6,h7,mul_pos (mul_pos h2 hp) hB]
  · have h := (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ k*(1+4*e)+2/t)).trans
      (mul_le_mul_of_nonneg_left (h8.trans h9) (by positivity))
    linarith only [h,h6,h7,mul_pos (mul_pos he hk) hp]
  · have h := (mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ k*(1+4*e)+2/t)).trans
      (mul_le_mul_of_nonneg_left h8 (by positivity))
    linarith only [h,h5,h6,mul_le_mul_of_nonneg_right h10 (mul_pos hk hp).le,
      mul_pos (mul_pos he hk) hp]

lemma allowance {b k D m v : ℕ} {e t : ℝ}
    (hb : 0 < b) (hk : 0 < k) (hd : 0 < D) (hv : 0 < v)
    (he : 0 < e) (he' : e ≤ 1/4) (ht : 0 < t)
    (hs : 100*(v:ℝ)*b*(2/t) ≤ e*k)
    (hm : (m:ℝ)-1 ≤ e*D/8) (hv' : (v:ℝ)*m ≤ (1+e)*D) :
    Allowance k D (4*b*D) m v e t := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := allowance_real (b:=(b:ℝ)) (k:=(k:ℝ)) (D:=(D:ℝ)) (v:=(v:ℝ))
    (u:=((4*b*D:ℕ):ℝ)) (by exact_mod_cast hb) (by positivity) (by exact_mod_cast hd)
    (by exact_mod_cast hv) he he' ht (by push_cast; rfl) hs hm hv'
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem scaled_budget {e t : ℝ} (he : 0 < e) (ht : 0 < t) {V : ℕ} (hV : 0 < V)
    (C₀ : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ b : ℕ, 0 < b ∧ 4*C₀*k ≤ 2^b ∧
      ∀ v : ℕ, v ≤ V → 100*(v:ℝ)*b*(2/t) ≤ e*k := by
  let M := 100*(V:ℝ)*(2/t)
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨K,hK⟩ := bit_budget (div_pos he hM) C₀
  refine ⟨K,?_⟩
  intro k hk
  obtain ⟨b,hb,h,h'⟩ := hK k hk
  refine ⟨b,hb,h,?_⟩
  intro v hv
  have hm : 100*(v:ℝ)*(2/t) ≤ M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hv)
      (by norm_num)) (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hM] at h'
  linarith only [h',mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) b)]

end Projections.Many

