/- Uniform word capacities for degrees at least two. -/
import Projections.JointCount
import Projections.JointApply

namespace Projections.Joint
noncomputable section
variable {m k d c : ℕ}

theorem start3 (hm : 3 ≤ m) (hk : k+2 ≤ 2*m) :
    ∀ e ≤ 3, ∀ b, 2*2^3*(7*size k 3) ≤ count m 10 e b := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  have H : 2*2^3*(7*size k 3) ≤ 1792*(5+2*t)^3 := by
    have h : k+1 ≤ 5+2*t := by omega
    unfold size
    norm_num
    nlinarith only [Nat.pow_le_pow_left h 3]
  intro e he b
  refine H.trans ?_
  have hm' : 1 ≤ 3+t := by omega
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with rfl|rfl|rfl|rfl
  · apply le_trans _ (count_lower hm' 9 0 b)
    norm_num [Nat.choose]
    nlinarith only [Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3),Nat.zero_le (t^4),
      Nat.zero_le (t^5),Nat.zero_le (t^6),Nat.zero_le (t^7),Nat.zero_le (t^8),Nat.zero_le (t^9)]
  · apply le_trans _ (count_lower hm' 8 1 b)
    norm_num [Nat.choose]
    nlinarith only [Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3),Nat.zero_le (t^4),
      Nat.zero_le (t^5),Nat.zero_le (t^6),Nat.zero_le (t^7),Nat.zero_le (t^8)]
  · apply le_trans _ (count_lower hm' 7 2 b)
    norm_num [Nat.choose]
    nlinarith only [Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3),Nat.zero_le (t^4),
      Nat.zero_le (t^5),Nat.zero_le (t^6),Nat.zero_le (t^7)]
  · apply le_trans _ (count_lower hm' 6 3 b)
    norm_num [Nat.choose]
    nlinarith only [Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3),Nat.zero_le (t^4),
      Nat.zero_le (t^5),Nat.zero_le (t^6)]

theorem start2 (hm : 4 ≤ m) (hk : k+2 ≤ 2*m) :
    ∀ e ≤ 2, ∀ b, 2*2^2*(7*size k 2) ≤ count m 7 e b := by
  have H : 2*2^2*(7*size k 2) ≤ 448*(2*m-1)^2 := by
    have h : k+1 ≤ 2*m-1 := by omega
    unfold size
    norm_num
    nlinarith only [Nat.pow_le_pow_left h 2]
  intro e he b
  refine H.trans ?_
  by_cases hh : m < 8
  · rcases (show m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with rfl|rfl|rfl|rfl <;>
      rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl|rfl|rfl <;> cases b <;> decide
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ m by omega)
  rw [show 2*(8+t)-1 = 15+2*t by omega]
  have hm' : 1 ≤ 8+t := by omega
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl|rfl|rfl
  · apply le_trans _ (count_lower hm' 6 0 b)
    norm_num [Nat.choose]
    nlinarith only [Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3),Nat.zero_le (t^4),
      Nat.zero_le (t^5),Nat.zero_le (t^6)]
  · apply le_trans _ (count_lower hm' 5 1 b)
    norm_num [Nat.choose]
    nlinarith only [Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3),Nat.zero_le (t^4),
      Nat.zero_le (t^5)]
  · apply le_trans _ (count_lower hm' 4 2 b)
    norm_num [Nat.choose]
    nlinarith only [Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3),Nat.zero_le (t^4)]

theorem grow_count (hm : 2 ≤ m) (hk : k+2 ≤ 2*m)
    (base : ∀ e ≤ 3, ∀ b, 2*2^3*(c*size k 3) ≤ count m 10 e b) (hd : 3 ≤ d) :
    ∀ e ≤ d, ∀ b, 2*2^d*(c*size k d) ≤ count m (3*d+1) e b := by
  induction d,hd using Nat.le_induction with
  | base => exact base
  | succ d _ ih =>
    intro e he b
    apply le_trans _ (grow3 hm ih e he b)
    have h : 4*(k+1) ≤ 3*(m+1)^2 := by nlinarith
    have hh := Nat.mul_le_mul_right (2*2^d*(c*size k d)) h
    unfold size at *
    rw [pow_succ,pow_succ]
    exact le_trans (le_of_eq (by ring)) hh

end
end Projections.Joint
