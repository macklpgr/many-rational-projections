import Projections.WordBudget
import Projections.WordOutput

/-! # From short words to the output projection -/
noncomputable section
namespace Projections.Many

namespace Setup

variable {P : Sample} {k D u m : ℕ} {r : Fin k → ℚ} {t e : ℝ}
    (z : Setup P r D (2^u) t e)
include z

lemma grow (hu : (u:ℝ)*(2/t) ≤ e*((k:ℝ)*D))
    (hw : (u:ℝ)*(2/t) + ((m:ℝ)-1)*((k:ℝ)*(1+4*e)+2/t) ≤ e*((k:ℝ)*D))
    {j n : ℕ} (hj : j ≤ m) (hn : 0 < n) (hsize : k^j*n ≤ 2^u) :
    P.growth r j n ≤ ((u:ℝ)*(2/t)+(j:ℝ)*((k:ℝ)*(1+4*e)+2/t))*P.cost r D t := by
  have hk := z.size_pos
  have ht := z.tolerance
  have he := z.positive
  induction j generalizing n with
  | zero =>
    rw [pow_zero,one_mul] at hsize
    simpa only [Nat.cast_zero,zero_mul,add_zero] using
      (P.growth_zero r hn).trans (z.g_bound hu hsize)
  | succ j ih =>
    have hjs : (j:ℝ) ≤ (m:ℝ)-1 := le_sub_iff_add_le.mpr (by exact_mod_cast hj)
    have hm := mul_le_mul_of_nonneg_right hjs
      (show 0 ≤ (k:ℝ)*(1+4*e)+2/t by positivity)
    have bound := mul_le_mul_of_nonneg_right
      ((add_le_add_right hm ((u:ℝ)*(2/t))).trans hw) z.pos.le
    rw [pow_succ,mul_assoc] at hsize
    have hsz : k^j*n ≤ 2^u :=
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hk)).trans hsize
    have hj' : j ≤ m := Nat.le_of_succ_le hj
    have h1 := ih hj' hn hsz
    have h2 := ih hj' (Nat.mul_pos hk hn) hsize
    have h3 := (z.batch_charge hn hsz (h1.trans bound)).2.2
    have h4 := (z.batch_charge (Nat.mul_pos hk hn) hsize (h2.trans bound)).1
    rw [Nat.cast_succ]
    unfold Sample.growth at *
    linarith only [h2, mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) k),
      h4,(P.batch r j (k*n)).A_le_B,P.batch_next r hk j n]

lemma control {a : ℕ} (ha : 2 ≤ a)
    (hs : k^m*(a*a^2) ≤ 2^u)
    (hu : (u:ℝ)*(2/t) ≤ e*((k:ℝ)*D))
    (hw : (u:ℝ)*(2/t) + ((m:ℝ)-1)*((k:ℝ)*(1+4*e)+2/t) ≤ e*((k:ℝ)*D)) :
    P.block r m (a*a^2) - P.B.h + (a:ℝ)*(P.g (a^2+1)-P.g (a^2)) ≤
      (2*(u:ℝ)*(2/t)+(m:ℝ)*((k:ℝ)*(1+4*e)+2/t))*P.cost r D t := by
  have hk := z.size_pos
  have hp : 0 < a := by omega
  have hn : a^2 ≤ 2^u := (Nat.le_mul_of_pos_left _ hp).trans
    ((Nat.le_mul_of_pos_left _ (pow_pos hk m)).trans hs)
  have hb := z.grow hu hw (le_refl m) (by positivity) hs
  rw [Sample.block_eq]
  unfold Sample.growth at hb
  linarith only [hb,(P.mask ha).trans (z.g_bound hu hn)]

end Setup
end Projections.Many

