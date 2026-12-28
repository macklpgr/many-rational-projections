import Projections.WordAllowance
import Projections.WordRows

/-! Bit counts for the uniform quantitative bound. -/
noncomputable section
namespace Projections.Many.Start.Rate

/-- A fixed lifting order v incurs at most v^(3v) signed entries per term. -/
def ShortRoots : Prop :=
  ∀ v : ℕ, 0 < v → ∃ C : ℕ, 0 < C ∧ C ≤ v^(3*v) ∧ Lift v C

variable {k b D m v C : ℕ} {e t : ℝ}

private lemma fits_rate (hk : 0 < k) (hd : 0 < D) (hbits : 2*k ≤ 2^b)
    (hm : m ≤ D) (hv : v ≤ k) (hv' : v ≤ 2*D) (hc : C ≤ v^(3*v)) :
    let a := 2*((2*k)^D*C)
    k^m*(a*a^2) ≤ 2^(4*(8*b)*D) := by
  let a := 2*((2*k)^D*C)
  have h₀ : k ≤ 2*k := by omega
  have h₁ : C ≤ (2*k)^(6*D) :=
    hc.trans ((Nat.pow_le_pow_left (hv.trans h₀) _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega)))
  have h₂ : 2 ≤ (2*k)^D := (show 2 ≤ 2*k by omega).trans (Nat.le_pow hd)
  have ha : a ≤ (2*k)^(8*D) := by
    refine (Nat.mul_le_mul h₂ (Nat.mul_le_mul_left _ h₁)).trans_eq ?_
    rw [←pow_add,←pow_add]
    congr 1
    ring
  have h₃ : k^m ≤ (2*k)^(8*D) :=
    (Nat.pow_le_pow_left h₀ _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  refine (Nat.mul_le_mul h₃ (Nat.mul_le_mul ha (Nat.pow_le_pow_left ha 2))).trans ?_
  rw [←pow_mul,←pow_add,←pow_add]
  refine (Nat.pow_le_pow_left hbits _).trans_eq ?_
  rw [←pow_mul]
  congr 1
  ring

lemma plan (hroot : ShortRoots) (hk : 0 < k) (hd : 0 < D)
    (hb : 0 < b) (hbits : 2*k ≤ 2^b)
    (he : 0 < e) (he' : e ≤ 1/4) (ht : 0 < t) (ht' : t ≤ 1)
    (h : 1000000*(b:ℝ) ≤ e*k*t) :
    ∃ C v m u : ℕ, 0 < C ∧ 0 < m ∧ D ≤ v*m ∧ Lift v C ∧
      (let a := 2*((2*k)^D*C)
       k^m*(a*a^2) ≤ 2^u) ∧
      1 ≤ e*((k:ℝ)*D)*t ∧
      Allowance k D u m v e (t/(32*e)) := by
  obtain ⟨m,v,hm,hmd,hv,hvV,hvm,hm',hv'⟩ := lengths he he' hd
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
  have h₁ : (v:ℝ) * e ≤ 9 := by
    have h₂ : (v:ℝ) < 8/e + 1 :=
      lt_of_le_of_lt (by exact_mod_cast hvV : (v:ℝ) ≤ ⌈8/e⌉₊)
        (Nat.ceil_lt_add_one (by positivity))
    have h₃ := mul_lt_mul_of_pos_right h₂ he
    rw [add_mul,div_mul_cancel₀ _ he.ne'] at h₃
    linarith only [h₃,he']
  have hvk : v ≤ k := by
    have h₂ := mul_le_of_le_one_right (by positivity : 0 ≤ e*(k:ℝ)) ht'
    have h₃ : (v:ℝ) ≤ k := by
      apply le_of_mul_le_mul_right _ he
      linarith only [h₁,hb',h₂,h]
    exact_mod_cast h₃
  have hvd : v ≤ 2*D := by
    have h₂ : (1:ℝ) ≤ m := by exact_mod_cast hm
    have h₃ := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ v) h₂
    have h₄ : (v:ℝ) ≤ 2*D := by
      linarith only [h₃,hv',mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α:=ℝ) D),hd']
    exact_mod_cast h₄
  obtain ⟨C,hC,hC',hL⟩ := hroot v hv
  refine ⟨C,v,m,4*(8*b)*D,hC,hm,hvm,hL,fits_rate hk hd hbits hmd hvk hvd hC',?_,?_⟩
  · have hx := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) D)
    linarith only [hx,one_le_mul_of_one_le_of_one_le hb' hd']
  · have hs : 100*(v:ℝ)*((8*b:ℕ):ℝ)*(2/(t/(32*e))) ≤ e*k := by
      push_cast
      rw [show 2/(t/(32*e)) = 64*e/t by rw [div_div_eq_mul_div]; ring,← mul_div_assoc,div_le_iff₀ ht]
      linarith only [h,hb',mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) b)]
    exact allowance (by positivity) hk hd hv he he' (by positivity) hs hm' hv'

end Projections.Many.Start.Rate
