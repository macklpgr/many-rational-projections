import Projections.WordOutputMetric
import Mathlib.Data.Matrix.Mul

/-! # Factoring an entropy cost through commuting matrix powers -/

noncomputable section
namespace Projections.WordOutput
open SlopesFinite
open scoped BigOperators

variable {G J : Type} [AddCommGroup G] [Module ℚ G] [Fintype J]

/-- A rational matrix acting on a vector of arbitrary module elements. -/
def act (A : Matrix J J ℚ) (x : J → G) : J → G := fun i => ∑ j, A i j • x j

theorem act_sub (A : Matrix J J ℚ) (x y : J → G) :
    act A (x-y) = act A x - act A y := by
  funext i
  simp only [act,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]

theorem act_mul (A B : Matrix J J ℚ) :
    act (G:=G) (A*B) = act A ∘ act B := by
  funext x i
  simp only [Function.comp_apply,act,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]

variable [DecidableEq J]

theorem act_one : act (G:=G) (1 : Matrix J J ℚ) = id := by
  funext x i
  simp [act,Matrix.one_apply,ite_smul]

theorem act_scalar (p : ℚ) (x : J → G) :
    act (p • (1 : Matrix J J ℚ)) x = p • x := by
  funext i
  simp [act,Matrix.smul_apply,Matrix.one_apply,ite_smul]

theorem inj_of_pow {v : ℕ} (hv : 0 < v) {q : ℚ} (hq : q ≠ 0)
    {B : Matrix J J ℚ} (hb : B^v = q • (1 : Matrix J J ℚ)) :
    Function.Injective (act (G:=G) B) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  intro x y h
  have he := congrArg (act (B^k)) h
  change (act (B^k) ∘ act B) x = (act (B^k) ∘ act B) y at he
  rw [←act_mul,←pow_succ,hb,act_scalar,act_scalar] at he
  exact smul_right_injective _ hq he

theorem inj_pow {B : Matrix J J ℚ} (hb : Function.Injective (act (G:=G) B)) (n : ℕ) :
    Function.Injective (act (G:=G) (B^n)) := by
  induction n with
  | zero => rw [pow_zero,act_one]; exact Function.injective_id
  | succ n ih => rw [pow_succ,act_mul]; exact ih.comp hb

variable (U : State (J → G))

omit [DecidableEq J] in
theorem common (A B C : Matrix J J ℚ) (hc : Function.Injective (act (G:=G) C)) :
    dist U (act (C*A)) (act (C*B)) = dist U (act A) (act B) := by
  rw [act_mul,act_mul]
  exact dist_map U _ _ _ hc (act_sub C)

/-- Split the difference of the powers at A Bⁿ, then cancel a common
injective map on each side. This is the only place requiring commutation. -/
theorem dist_pow (A B : Matrix J J ℚ) (hc : Commute A B)
    (ha : Function.Injective (act (G:=G) A)) (hb : Function.Injective (act (G:=G) B))
    {v : ℕ} (hv : 0 < v) :
    dist U (act (A^v)) (act (B^v)) ≤ (v:ℝ)*dist U (act A) (act B) := by
  induction v with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have hn' : 0 < n := by omega
    have hz : Function.Injective (act (G:=G) (A*B^n)) := by
      rw [act_mul]
      exact ha.comp (inj_pow hb n)
    have h := dist_triangle U (act (A^(n+1))) (act (A*B^n)) (act (B^(n+1))) hz
    rw [pow_succ' A,common U _ _ _ ha,(hc.pow_right n).eq,pow_succ B,
      common U _ _ _ (inj_pow hb n)] at h
    rw [pow_succ' A,pow_succ B,Nat.cast_succ,add_mul,one_mul]
    exact h.trans (add_le_add_left (ih hn') _)

end Projections.WordOutput
