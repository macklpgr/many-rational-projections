/- Adapted from Astra, sum-difference-rational-complexity, Apache-2.0.
   Modified for this project. Parameter choices for the joint entropy
   bound, including the two exceptional short-row cases. -/
import Projections.JointCapacity

namespace Projections.Joint
noncomputable section
variable {k d m c : ℕ}

theorem uniform (hc : 0 < c)
    (caps : ∀ e ≤ d, ∀ b, 2*2^d*(c*size k d) ≤ count m (3*d+1) e b)
    {M : ℝ} (hM : 0 < M) (hp : (1+1/(c:ℝ))*((1+1/M)^(3*d+1)-1) ≤ 1)
    (cost : M*((m:ℝ)+k) ≤ 8*((k:ℝ)+1)*d) : Nonempty (Parameters k d) := by
  let n := c*size k d
  have hs : 0 < size k d := by unfold size; positivity
  have hn : 0 < n := Nat.mul_pos hc hs
  refine ⟨⟨m,3*d+1,n,n,M,1/c,hn,le_rfl,hM,hp,?_,?_,?_,cost⟩⟩
  · unfold load n
    push_cast
    field_simp
    simp
  · refine le_trans ?_ (caps 0 (Nat.zero_le _) false)
    change n+1 ≤ 2*2^d*n
    have hl : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
    nlinarith [Nat.mul_le_mul_right n hl]
  · intro e he b
    simpa [width,n] using caps e he b

theorem amplifier7 (J : ℕ) (hJ : 0 < J) :
    (1+1/((7:ℕ):ℝ))*((1+1/((8/5)*(J:ℝ)))^J-1) ≤ 1 := by
  have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ
  have ub : 1+1/((8/5)*(J:ℝ)) ≤ Real.exp (1/((8/5)*(J:ℝ))) := by
    simpa [add_comm] using Real.add_one_le_exp (1/((8/5)*(J:ℝ)))
  have hp := pow_le_pow_left₀ (by positivity) ub J
  rw [← Real.exp_nat_mul,show (J:ℝ)*(1/((8/5)*(J:ℝ))) = 5/8 by field_simp] at hp
  have hk : Real.exp (5/8) < 15/8 := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15/8) h 8
    rw [← Real.exp_nat_mul,show ((8:ℕ):ℝ)*(5/8) = ((5:ℕ):ℝ)*1 by norm_num,
      Real.exp_nat_mul] at hh
    have hx := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 5
    exact (by norm_num : ¬(15/8 : ℝ)^8 ≤ 2.7182818286^5) (hh.trans hx)
  push_cast
  linarith only [hp,hk]

theorem amplifier4 (J : ℕ) (hJ : 0 < J) :
    (1+1/((4:ℕ):ℝ))*((1+1/((9/5)*(J:ℝ)))^J-1) ≤ 1 := by
  have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ
  have ub : 1+1/((9/5)*(J:ℝ)) ≤ Real.exp (1/((9/5)*(J:ℝ))) := by
    simpa [add_comm] using Real.add_one_le_exp (1/((9/5)*(J:ℝ)))
  have hp := pow_le_pow_left₀ (by positivity) ub J
  rw [← Real.exp_nat_mul,show (J:ℝ)*(1/((9/5)*(J:ℝ))) = 5/9 by field_simp] at hp
  have hk : Real.exp (5/9) < 9/5 := by
    by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/5) h 9
    rw [← Real.exp_nat_mul,show ((9:ℕ):ℝ)*(5/9) = ((5:ℕ):ℝ)*1 by norm_num,
      Real.exp_nat_mul] at hh
    have hx := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 5
    exact (by norm_num : ¬(9/5 : ℝ)^9 ≤ 2.7182818286^5) (hh.trans hx)
  push_cast
  linarith only [hp,hk]

theorem quadratic_small (hk : 1 ≤ k) (hk' : k ≤ 2) : Nonempty (Parameters k 2) := by
  let g := load k 2 130 300
  let M : ℝ := 16*((k:ℝ)+1)/(2+(k:ℝ))
  refine ⟨⟨2,7,130,300,M,g,by decide,by decide,by unfold M; positivity,?_,le_rfl,
    by decide,?_,?_⟩⟩
  · rcases (show k=1 ∨ k=2 by omega) with rfl|rfl <;> norm_num [g,M,load,size]
  · intro e he b
    rcases (show e=0 ∨ e=1 ∨ e=2 by omega) with rfl|rfl|rfl <;> cases b <;> decide
  · unfold M
    push_cast
    rw [div_mul_cancel₀ _ (by positivity)]
    linarith

theorem quadratic (hk : 1 ≤ k) : Nonempty (Parameters k 2) := by
  by_cases h : k ≤ 2
  · exact quadratic_small hk h
  by_cases h' : k = 4
  · subst k
    apply uniform (m:=3) (c:=5) (M:=80/7) (by decide) _ (by norm_num) (by norm_num) (by norm_num)
    intro e he b
    rcases (show e=0 ∨ e=1 ∨ e=2 by omega) with rfl|rfl|rfl <;> cases b <;> decide
  let m := (k+3)/2
  have hm : 2*m ≤ k+3 := by dsimp [m];omega
  apply uniform (m:=m) (c:=7) (M:=32/3) (by decide) _ (by norm_num) (by norm_num)
  · have hr : 2*(m:ℝ) ≤ (k:ℝ)+3 := by exact_mod_cast hm
    push_cast
    linarith
  by_cases h3 : k = 3
  · subst k
    intro e he b
    rcases (show e=0 ∨ e=1 ∨ e=2 by omega) with rfl|rfl|rfl <;> cases b <;> decide
  exact start2 (by dsimp [m];omega) (by dsimp [m];omega)

theorem parameters (hk : 1 ≤ k) (hd : 2 ≤ d) : Nonempty (Parameters k d) := by
  by_cases h : d = 2
  · subst d
    exact quadratic hk
  have hd' : 3 ≤ d := by omega
  have hrd : (3:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd'
  by_cases h2 : k = 2
  · subst k
    have base : ∀ e ≤ 3, ∀ b, 2*2^3*(4*size 2 3) ≤ count 2 10 e b := by
      intro e he b
      rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=3 by omega) with rfl|rfl|rfl|rfl <;> cases b <;> decide
    apply uniform (c:=4) (by decide) (grow_count (by decide) (by decide) base hd')
      (M:=(9/5)*((3*d+1:ℕ):ℝ)) (by positivity) (amplifier4 _ (by omega))
    push_cast
    linarith
  let m := (k+3)/2
  have hm : 2*m ≤ k+3 := by dsimp [m];omega
  have hm' : k+2 ≤ 2*m := by dsimp [m];omega
  have hh : 2 ≤ m := by dsimp [m];omega
  have base : ∀ e ≤ 3, ∀ b, 2*2^3*(7*size k 3) ≤ count m 10 e b := by
    by_cases h1 : k = 1
    · subst k
      intro e he b
      rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=3 by omega) with rfl|rfl|rfl|rfl <;> cases b <;> decide
    exact start3 (by omega) hm'
  apply uniform (c:=7) (by decide) (grow_count hh hm' base hd')
    (M:=(8/5)*((3*d+1:ℕ):ℝ)) (by positivity) (amplifier7 _ (by omega))
  have hr : 2*(m:ℝ) ≤ (k:ℝ)+3 := by exact_mod_cast hm
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (d:ℝ) by positivity),
    mul_le_mul_of_nonneg_right hrd (show 0 ≤ (k:ℝ) by positivity)]
end
end Projections.Joint
