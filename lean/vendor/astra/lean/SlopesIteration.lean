/- Adapted from Astra, sum-difference-rational-complexity, Apache-2.0.
   Modified for this project. Optimized and combined the entropy budgets. -/
import SlopesNearMin
import Mathlib.Analysis.Complex.ExponentialBounds
/-! A smaller multiplier lets the negative term in the minimization
budget absorb the cost of removing the auxiliary information. -/
namespace SlopesFinite
open scoped BigOperators

theorem amplifier_lt_three_halves (J : ℕ) (hJ : 0 < J) :
    (1 + 1 / ((5/2)*(J:ℝ))) ^ J < 3/2 := by
  have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ
  have ub : 1 + 1 / ((5/2)*(J:ℝ)) ≤ Real.exp (1 / ((5/2)*(J:ℝ))) := by
    simpa [add_comm] using Real.add_one_le_exp (1/((5/2)*(J:ℝ)))
  have hp := pow_le_pow_left₀ (by positivity) ub J
  rw [← Real.exp_nat_mul,show (J:ℝ)*(1/((5/2)*(J:ℝ))) = 2/5 by field_simp] at hp
  apply hp.trans_lt
  by_contra! h
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/2) h 5
  rw [← Real.exp_nat_mul,show ((5:ℕ):ℝ)*(2/5) = ((2:ℕ):ℝ)*1 by norm_num,
      Real.exp_nat_mul] at hh
  have hx := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 2
  exact (by norm_num : ¬(3/2 : ℝ)^5 ≤ 2.7182818286^2) (hh.trans hx)

/-- The optimized recurrence pays for both the output and the lost
side information from the same budget. -/
theorem eq6_iterate {J m : ℕ} (hJ : 0 < J) (hm : 1 ≤ m)
    {E ε Δ : ℝ} (hε : 0 ≤ ε) (u : ℕ → ℝ) (h0 : u 0 = 0)
    (hbudget : 0 ≤ E+ε-((1+1/((5/2)*(J:ℝ)))-1)*Δ)
    (step : ∀ t < J, u (t+1) ≤ (1+1/((5/2)*(J:ℝ)))*u t + E + (m:ℝ)^t*ε
        - ((1+1/((5/2)*(J:ℝ)))-1)*Δ) :
    Δ + 2*u J ≤ (5/2)*(J:ℝ)*(E+(m:ℝ)^J*ε) := by
  let M := (5/2)*(J:ℝ)
  let K := 1+1/M
  let B := E+(m:ℝ)^J*ε-(K-1)*Δ
  have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hM : 0 < M := by dsimp [M]; positivity
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hb : 0 ≤ B := by
    change 0 ≤ E+ε-(K-1)*Δ at hbudget
    dsimp only [B]
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=J) hm') hε]
  have e : M*(K-1) = 1 := by dsimp [K]; field_simp; ring
  have hrec (t) : M*(K^(t+1)-1) = K*(M*(K^t-1))+1 := by
    rw [pow_succ]
    linarith only [e]
  have bound : ∀ t ≤ J, u t ≤ M*(K^t-1)*B := by
    intro t
    induction t with
    | zero => intro _; simp [h0]
    | succ t ih =>
      intro ht
      have hlt : t < J := Nat.lt_of_succ_le ht
      have hp := pow_le_pow_right₀ hm' hlt.le
      have hstep : u (t+1) ≤ K * u t + B := by
        dsimp [B,K,M]
        linarith [step t hlt,mul_le_mul_of_nonneg_right hp hε]
      calc
        _ ≤ K*u t+B := hstep
        _ ≤ K*(M*(K^t-1)*B)+B :=
          add_le_add (mul_le_mul_of_nonneg_left (ih hlt.le) hk) le_rfl
        _ = M*(K^(t+1)-1)*B := by rw [hrec]; ring
  have hpow : K^J ≤ 3/2 := (amplifier_lt_three_halves J hJ).le
  have hlast : M*(K^J-1)*B ≤ M*(1/2)*B := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hM.le) hb
  have hfin : Δ + M*B = M*(E+(m:ℝ)^J*ε) := by
    unfold B
    rw [mul_sub,←mul_assoc M (K-1),e,one_mul]
    ring
  change Δ + 2*u J ≤ M*(E+(m:ℝ)^J*ε)
  linarith only [hfin,(bound J le_rfl).trans hlast]

end SlopesFinite
