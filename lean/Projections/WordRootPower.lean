import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Ring

/-! # Frobenius identity for a primitive twist

If xy = ζ yx, the polynomial (x + t y)^v is unchanged on replacing
t by ζ t. Averaging over the orbit annihilates the mixed terms. -/
open Finset
noncomputable section
namespace Projections.WordRoot

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {ζ : K} {v : ℕ}

private theorem scale_pow {x y : A} (hc : x*y = ζ • (y*x)) (n : ℕ) :
    (x+y)^(n+1) - (x+ζ • y)^(n+1) =
      (1-ζ^(n+1)) • (y * (x+y)^n) := by
  have he : (x+ζ • y)*y = ζ • (y*(x+y)) := by
    rw [add_mul,hc,smul_mul_assoc,mul_add,smul_add]
  induction n with
  | zero =>
      rw [pow_one,pow_one,pow_one,pow_zero,mul_one,sub_smul,one_smul]
      abel
  | succ n ih =>
      calc
        _ = (1-ζ) • (y * (x+y)^(n+1)) +
            (x+ζ • y) * ((x+y)^(n+1)-(x+ζ • y)^(n+1)) := by
          rw [pow_succ' (x+y) (n+1),pow_succ' (x+ζ • y) (n+1),sub_smul,one_smul,
            mul_sub,add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc]
          abel
        _ = (1-ζ) • (y * (x+y)^(n+1)) +
            ((1-ζ^(n+1))*ζ) • (y * (x+y)^(n+1)) := by
          rw [ih,mul_smul_comm,←mul_assoc,he,smul_mul_assoc,mul_assoc,smul_smul,
            ←pow_succ' (x+y)]
        _ = _ := by rw [←add_smul,pow_succ ζ (n+1)];congr 1;ring

private theorem orbit (hζ : IsPrimitiveRoot ζ v) {j : ℕ} (hj : j ≤ v) :
    ∑ k ∈ range v, (ζ^k)^j = if j = 0 ∨ j = v then (v:K) else 0 := by
  simp_rw [←pow_mul,mul_comm _ j,pow_mul]
  split
  · next h =>
      rcases h with rfl | rfl
      · simp
      · simp [hζ.pow_eq_one]
  · next h =>
      have he := geom_sum_mul (ζ^j) v
      rw [←pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow,sub_self] at he
      exact (mul_eq_zero.mp he).resolve_right
        (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)))

private def coeff (x y : A) (ζ : K) (v n j : ℕ) :=
  ∑ k ∈ range v, (ζ^k)^j • ((x+ζ^k • y)^n)

private theorem step (x y : A) (ζ : K) (v n j : ℕ) :
    coeff x y ζ v (n+1) j = x * coeff x y ζ v n j + y * coeff x y ζ v n (j+1) := by
  unfold coeff
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [pow_succ',add_mul,smul_mul_assoc,smul_add,mul_smul_comm,mul_smul_comm,
    smul_smul,←pow_succ]

private theorem coeff_eq (hζ : IsPrimitiveRoot ζ v) (hv : 0 < v)
    (x y : A) {n j : ℕ} (h : n+j ≤ v) :
    coeff x y ζ v n j =
      (if j=0 then (v:K) • x^n else 0) +
      (if n+j=v then (v:K) • y^n else 0) := by
  induction n generalizing j with
  | zero =>
    unfold coeff
    simp only [pow_zero,←sum_smul,orbit hζ (show j ≤ v by omega)]
    by_cases hz : j=0
    · subst j; simp [hv.ne]
    · simp [hz]
  | succ n ih =>
    rw [step,ih (by omega),ih (by omega),if_neg (show n+j ≠ v by omega),
      if_neg (show j+1 ≠ 0 by omega),add_zero,zero_add,show n+(j+1)=n+1+j by omega,
      pow_succ' x,pow_succ' y]
    simp only [mul_ite,mul_zero,mul_smul_comm]

/-- Exact quantum binomial identity in arbitrary associative algebras. -/
theorem twisted_pow [CharZero K] (hζ : IsPrimitiveRoot ζ v) (hv : 0 < v)
    {x y : A} (hc : x*y = ζ • (y*x)) : (x+y)^v=x^v+y^v := by
  have hi (k : ℕ) : (x+ζ^k • y)^v = (x+y)^v := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hm : x*(ζ^k • y) = ζ • ((ζ^k • y)*x) := by
        rw [mul_smul_comm,smul_mul_assoc,hc,smul_comm]
      have he := scale_pow hm (v-1)
      rw [Nat.sub_add_cancel hv,hζ.pow_eq_one,sub_self,zero_smul] at he
      rw [pow_succ',mul_smul]
      exact (sub_eq_zero.mp he).symm.trans ih
  have h := coeff_eq hζ hv x y (n:=v) (j:=0) le_rfl
  unfold coeff at h
  simp only [pow_zero,one_smul,hi,sum_const,card_range,if_true,add_zero,←smul_add] at h
  rw [←Nat.cast_smul_eq_nsmul K] at h
  exact (smul_right_injective A (Nat.cast_ne_zero.mpr hv.ne' : (v:K) ≠ 0)) h

end Projections.WordRoot
