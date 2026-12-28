import Projections.WordLaw

/-! # Uniform choice of the length and number of word blocks -/
noncomputable section
namespace Projections.Many

/-- Leaves the choice of row cost independent of the degree. -/
lemma lengths {e : ℝ} (he : 0 < e) (he' : e ≤ 1/4) {D : ℕ} (hd : 0 < D) :
    ∃ m v : ℕ, 0 < m ∧ m ≤ D ∧ 0 < v ∧ v ≤ ⌈8/e⌉₊ ∧ D ≤ v*m ∧
      ((m:ℝ)-1) ≤ e*D/8 ∧ (v:ℝ)*m ≤ (1+e)*D := by
  let m := ⌊e*D/8⌋₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  have hm' : 0 < (m:ℝ) := by positivity
  have h₀ : (m:ℝ)-1 ≤ e*D/8 := by
    simpa only [m,Nat.cast_succ,add_sub_cancel_right] using
      Nat.floor_le (show 0 ≤ e*D/8 by positivity)
  have h₁ : e*D/8 < (m:ℝ) := by simpa only [m,Nat.cast_succ] using Nat.lt_floor_add_one (e*D/8)
  have hd' : 0 < (D:ℝ) := by positivity
  have hu : m ≤ D := by
    apply Nat.lt_succ_iff.mp
    have h : (m:ℝ) < D+1 := by
      linarith only [h₀,hd',mul_le_mul_of_nonneg_right he' hd'.le]
    exact_mod_cast h
  let v := ⌈(D:ℝ)/m⌉₊
  have hv : 0 < v := Nat.ceil_pos.mpr (by positivity)
  have hv' : v ≤ ⌈8/e⌉₊ := by
    apply Nat.ceil_le.mpr
    apply le_trans _ (Nat.le_ceil _)
    rw [div_le_div_iff₀ hm' he]
    linarith only [h₁]
  have hlo : D ≤ v*m := by
    exact_mod_cast (div_le_iff₀ hm').mp (Nat.le_ceil ((D:ℝ)/m))
  have hhi : v*m < D + m := by
    have h : (v:ℝ) < (D:ℝ)/m+1 := Nat.ceil_lt_add_one (by positivity)
    have h' := mul_lt_mul_of_pos_right h hm'
    rw [add_mul,div_mul_cancel₀ _ hm'.ne',one_mul] at h'
    exact_mod_cast h'
  have hhi' : (v:ℝ)*m + 1 ≤ D + (m:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hhi)
  exact ⟨m,v,hm,hu,hv,hv',hlo,h₀,by linarith only [hhi',h₀,mul_pos he hd']⟩

private lemma square_exp (n : ℕ) : n^2 ≤ 3*2^n := by
  by_cases h : 3 ≤ n
  · induction n,h using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2 n]
      nlinarith only [ih,hn]
  · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide

/-- Enough copies for the entries and their independent masks. -/
lemma bit_budget {x : ℝ} (hx : 0 < x) (C : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ b : ℕ, 0 < b ∧ 4*C*k ≤ 2^b ∧ (b:ℝ) ≤ x*k := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2/x + 48*C/x^2)
  refine ⟨K,?_⟩
  intro k hk
  have h : 2/x + 48*C/x^2 < (k:ℝ) := hK.trans_le (by exact_mod_cast hk)
  have h1 : 2/x < (k:ℝ) := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h
  have h2 : 48*C/x^2 < (k:ℝ) := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) h
  have hk' : 0 < (k:ℝ) := (by positivity : 0 < 2/x).trans h1
  let b := ⌈x*k/2⌉₊
  have hb : 0 < b := Nat.ceil_pos.mpr (by positivity)
  refine ⟨b,hb,?_,?_⟩
  · have h3 : (x*k/2)^2 ≤ (b:ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2
    have h4 : (b:ℝ)^2 ≤ 3*2^b := by exact_mod_cast square_exp b
    have h5 := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity : 0 < x^2)).mp h2) hk'
    have h6 : 4*(C:ℝ)*k ≤ 2^b := by linarith only [h3,h4,h5]
    exact_mod_cast h6
  · have h3 : (b:ℝ) < x*k/2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h3,(div_lt_iff₀ hx).mp h1]

lemma fits {b k C m D : ℕ} (hk : 0 < k) (hd : 0 < D) (hc : 0 < C) (hm : m ≤ D)
    (h : 4*C*k ≤ 2^b) :
    let a := 2*((2*k)^D*C)
    k^m*(a*a^2) ≤ 2^(4*b*D) := by
  let a := 2*((2*k)^D*C)
  have ha : a ≤ 2^(b*D) := by
    rw [pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left h D)
    calc
      _ = (2*C)*(2*k)^D := by unfold a; ring
      _ ≤ (2*C)^D*(2*k)^D := Nat.mul_le_mul_right _ (Nat.le_pow hd)
      _ = (4*C*k)^D := by rw [← mul_pow]; ring
  have hk' : k ≤ 2^b := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*C)).trans h
  have hl : k^m ≤ 2^(b*D) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_right hk hm).trans (Nat.pow_le_pow_left hk' D)
  exact (Nat.mul_le_mul hl (Nat.mul_le_mul ha (Nat.pow_le_pow_left ha 2))).trans_eq
    (by rw [← pow_mul,← pow_add,← pow_add]; congr 1; ring)

end Projections.Many

