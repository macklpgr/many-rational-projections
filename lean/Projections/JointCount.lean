/- Exact word counts for the joint estimate. -/
import Projections.JointWords

namespace Projections.Joint
open SlopesFinite SlopesFinite.State SlopesFinite.Polynomial
noncomputable section

variable {m k d e : ℕ}
def alternate : ℕ → Bool → Bool
  | 0, b => b
  | e+1, b => alternate e (!b)

theorem alt_not (e : ℕ) (b : Bool) : alternate e (!b) = !(alternate e b) := by
  induction e generalizing b with
  | zero => rfl
  | succ e ih => exact ih (!b)

theorem count_zero {n : ℕ} (h : n < e) (b : Bool) : count m n e b = 0 := by
  induction n generalizing e b with
  | zero => simp [count,h.ne']
  | succ n ih =>
    cases e with
    | zero => omega
    | succ e => rw [count,ih (by omega),ih (by omega),ih (by omega)]; simp

theorem count_cons (m n e : ℕ) (b : Bool) :
    count m (n+1) (e+1) b = count m n (e+1) b + m * count m n (e+1) (!b) + count m n e (!b) :=
  by rw [count]

theorem count_exact (m t e : ℕ) (b : Bool) :
    count m (t+e) e b = (t+e).choose e * count m t 0 (alternate e b) := by
  induction e generalizing t b with
  | zero => simp [alternate]
  | succ e ih =>
    induction t generalizing b with
    | zero =>
      rw [zero_add,count_cons,count_zero (Nat.lt_succ_self e),count_zero (Nat.lt_succ_self e)]
      simpa [alternate] using ih 0 (!b)
    | succ t it =>
      simp only [← Nat.add_assoc] at it
      rw [← Nat.add_assoc, count_cons, Nat.add_right_comm t 1 e, it b,it (!b)]
      have H := ih (t+1) (!b)
      rw [Nat.add_right_comm t 1 e] at H
      rw [H, Nat.choose_succ_succ (t+e+1) e]
      rw [alt_not,alternate,count]
      ring

theorem count_lower (hm : 1 ≤ m) (t e : ℕ) (b : Bool) :
    (t+1+e).choose e * (m+1)^t ≤ count m (t+1+e) e b := by
  rw [count_exact]
  refine Nat.mul_le_mul_left _ ?_
  generalize alternate e b = a
  induction t generalizing a with
  | zero => cases a <;> simp [count,hm]
  | succ t ih =>
    rw [count,pow_succ]
    nlinarith [ih a,Nat.mul_le_mul_left m (ih (!a))]

theorem grow3 (hm : 2 ≤ m) {t : ℕ} (h : ∀ e ≤ d, ∀ b, t ≤ count m (3*d+1) e b) :
    ∀ e ≤ d+1, ∀ b, 3*(m+1)^2*t ≤ count m (3*(d+1)+1) e b := by
  let n := 3*d+1
  have ha (j : ℕ) (hj : j ≤ d) (b : Bool) : (m+1)*t ≤ count m (n+1) j b := by
    have h1 : t ≤ count m n j b := h j hj b
    have h2 : m*t ≤ m*count m n j (!b) := Nat.mul_le_mul_left m (h j hj (!b))
    cases j <;> rw [count] <;> nlinarith
  have hb (j : ℕ) (hj : j ≤ d) (b : Bool) : (m+1)^2*t ≤ count m (n+2) j b := by
    have h1 := ha j hj b
    have h2 := Nat.mul_le_mul_left m (ha j hj (!b))
    cases j <;> rw [count] <;> nlinarith
  have hc (j : ℕ) (hj : j ≤ d) (b : Bool) : t ≤ count m (n+1) (j+1) b := by
    rw [count]
    exact (h j hj (!b)).trans (Nat.le_add_left _ _)
  have hd (j : ℕ) (hj : j ≤ d) (b : Bool) : 2*(m+1)*t ≤ count m (n+2) (j+1) b := by
    rw [count]
    nlinarith only [hc j hj b,Nat.mul_le_mul_left m (hc j hj (!b)),ha j hj (!b)]
  rw [show 3*(d+1)+1 = n+3 by dsimp [n]; omega]
  rintro (_|j) hj b
  · rw [count]
    nlinarith only [hb 0 (Nat.zero_le _) b,Nat.mul_le_mul_left m (hb 0 (Nat.zero_le _) (!b)),
      Nat.mul_le_mul_right ((m+1)^2*t) hm]
  · have hj' := Nat.le_of_succ_le_succ hj
    rw [count]
    nlinarith only [hd j hj' b,Nat.mul_le_mul_left m (hd j hj' (!b)),hb j hj' (!b)]
end
end Projections.Joint
