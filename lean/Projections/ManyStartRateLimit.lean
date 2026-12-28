import Projections.ManyStartRate
import Projections.Upper

/-! Uniform power-saving remainder in the coefficient at exact complexity. -/

namespace Projections
open Slopes Slopes.Total Slopes.Projections Slopes.Strips Real

private lemma shift_rate {k : ℝ} (hk : 1 ≤ k) :
    √(log (2*(k+1))/(k+1)) ≤ 2*√(log (2*k)/k) ∧
    1/(k+1) ≤ √(log (2*k)/k) := by
  have hp := zero_lt_one.trans_le hk
  have ht : 1/2 ≤ log (2*k) :=
    (show 1/2 ≤ log 2 by linarith only [log_two_gt_d9]).trans
      (log_le_log (by norm_num) (by linarith only [hk]))
  have hpos : 0 < log (2*k) := by linarith only [ht]
  constructor
  · have hlog := log_le_log (by positivity) (show 2*(k+1) ≤ (2*k)^2 by nlinarith only [hk])
    rw [log_pow,Nat.cast_ofNat] at hlog
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity)]
    refine ⟨by positivity,?_⟩
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_le_mul_of_nonneg_right hlog hp.le,hpos,mul_pos hpos hp]
  · apply le_sqrt_of_sq_le
    rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (k+1)),sq_nonneg k]

/-- Absolute C, all k,D ≥ 1. Here k counts the *additional* directions,
as in Li's set of deficits. -/
theorem uniform_coefficient_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k D : ℕ, 0 < k → 0 < D →
      |((k:ℝ)*D)*sInf (deficits k D)-1| ≤ C*√(log (2*k)/k) := by
  obtain ⟨C,hC,loc⟩ := Many.uniform_rate
  refine ⟨2*C+1,by linarith only [hC],?_⟩
  intro k D hk hd
  have hlo : 1-C*√(log (2*((k:ℝ)+1))/((k:ℝ)+1)) ≤
      (((k:ℝ)+1)*D)*sInf (deficits k D) := by
    rw [mul_comm _ (sInf (deficits k D)),← div_le_iff₀ (by positivity)]
    apply le_csInf
    · obtain ⟨z,hz⟩ := power_nonempty hk hd
      exact ⟨z,power_subset k D hz⟩
    · rintro z ⟨R,s,h,rfl⟩
      have hr := loc R s D hd h.complexity.2.1
      rw [h.length] at hr
      exact (div_le_iff₀ (by positivity)).mpr hr
  have hi := (le_div_iff₀ (by positivity)).mp (Frame.uniform_upper hk hd)
  have hpos : 0 ≤ sInf (deficits k D) := Real.sInf_nonneg (deficit_nonneg k D)
  have hdk : (D:ℝ)*sInf (deficits k D) ≤ 1/((k:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hi,hpos]
  obtain ⟨h₁,h₂⟩ := shift_rate (by exact_mod_cast hk : (1:ℝ) ≤ k)
  have hc := zero_le_one.trans hC
  rw [abs_le]
  exact ⟨by linarith only [hlo,hdk,h₂,mul_le_mul_of_nonneg_left h₁ hc],
    by linarith only [hi,hpos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) hpos,
      mul_nonneg hc (sqrt_nonneg (log (2*k)/k)),sqrt_nonneg (log (2*k)/k)]⟩

end Projections
