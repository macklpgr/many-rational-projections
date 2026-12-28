import Projections.WordList

/-! # Bounding a full block of independent words -/
noncomputable section
namespace Projections.Many
open Polar SlopesFinite
attribute [local instance] State.finite

namespace Sample
variable (P : Sample) {k : ℕ} (r : Fin k → ℚ)

/-- Increment above the original second marginal. -/
def growth (j n : ℕ) := (P.batch r j n).B.h - P.B.h

lemma growth_zero {n : ℕ} (hn : 0 < n) : P.growth r 0 n ≤ P.g n := by
  have h := (State.h_Iso (copiesOne P.A)).trans_le (iid_mono P.A hn)
  unfold growth g
  rw [(P.zero_batch r n).2]
  linarith only [h]

lemma doubled (n : ℕ) : P.g (2*n) - P.g n ≤ (P.batch r 0 n).R 2 := by
  let Q := P.batch r 0 n
  have h := Q.joint_le
  change P.g (2*n) - P.g n ≤
    (copies Q.A 2).h + (copies Q.B 2).h - Q.joint
  have hcp := P.copy_batch r 0 n 2
  have hz := P.zero_batch r (2*n)
  have ha : (copies Q.A 2).h = (copies P.A (2*n)).h := hcp.1.trans hz.1
  have hb : (copies Q.B 2).h = (copies P.B (2*n)).h := hcp.2.trans hz.2
  have he : Q.joint ≤ (copies P.A n).h + (copies P.B n).h :=
    h.trans_eq (congrArg₂ (· + ·) (P.zero_batch r n).1 (P.zero_batch r n).2)
  rw [ha,hb]
  unfold g
  linarith only [he]

lemma increment {n : ℕ} (hn : 0 < n) :
    ((n:ℝ)-1)*(P.g (n+1)-P.g n) ≤ P.g n := by
  induction n,hn using Nat.le_induction with
  | base => simp [P.g_one]
  | succ n hn ih =>
    have h : P.g (n+1+1) - P.g (n+1) ≤ P.g (n+1) - P.g n :=
      P.g_concave (Nat.le_succ n)
    push_cast
    linarith only [ih,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)]

lemma mask {a : ℕ} (ha : 2 ≤ a) :
    (a:ℝ) * (P.g (a^2+1) - P.g (a^2)) ≤ P.g (a^2) := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hp : (a:ℝ) ≤ ((a^2:ℕ):ℝ)-1 := by push_cast; nlinarith only [ha']
  exact (mul_le_mul_of_nonneg_right hp
    (sub_nonneg.mpr (P.g_mono (Nat.le_succ _)))).trans
    (P.increment (pow_pos (by omega) _))

end Sample

namespace Setup
variable {P : Sample} {k D u : ℕ} {r : Fin k → ℚ} {t e : ℝ}
    (z : Setup P r D (2^u) t e)
include z

lemma batch_charge {j n : ℕ} (hn : 0 < n) (hsize : k^j*n ≤ 2^u)
    (h : P.growth r j n ≤ e*((k:ℝ)*D)*P.cost r D t) :
    (P.batch r j n).C ≤ (2/t)*P.cost r D t ∧
    (P.batch r j n).R 2 ≤ (2/t)*P.cost r D t ∧
    (P.batch r j n).avg r ≤ (1+4*e)*P.cost r D t := by
  let i : Slots k j n := (fun _ => z.unitIndex, ⟨0,hn⟩)
  have hi : weights r j n i = 1 := by simp [weights,i,word,z.letter]
  have hc := z.small_cost (weights r j n) i hi (by rwa [slots_card]) h
  have hq := z.small_charges _ hc
  exact ⟨hq.1,hq.2,((P.batch r j n).avg_cost r D z.tolerance.le).trans hc⟩

lemma g_powers (hu : (u:ℝ)*(2/t) ≤ e*((k:ℝ)*D)) {a : ℕ} (ha : a ≤ u) :
    P.g (2^a) ≤ (a:ℝ)*(2/t)*P.cost r D t := by
  have ht := z.tolerance
  induction a with
  | zero => simp [P.g_one]
  | succ a ih =>
    have ha' : a ≤ u := by omega
    have he := ih ha'
    have hm : (a:ℝ)*(2/t) ≤ e*((k:ℝ)*D) :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ha') (by positivity)).trans hu
    have hp : 0 < 2^a := by positivity
    have hs : k^0*2^a ≤ 2^u := by
      rw [pow_zero,one_mul]
      exact Nat.pow_le_pow_right (by decide) ha'
    have hq := (z.batch_charge hp hs ((P.growth_zero r hp).trans
      (he.trans (mul_le_mul_of_nonneg_right hm z.pos.le)))).2.1
    have hd := (P.doubled r (2^a)).trans hq
    rw [pow_succ',Nat.cast_succ]
    linarith only [hd,he]

lemma g_bound (hu : (u:ℝ)*(2/t) ≤ e*((k:ℝ)*D)) {n : ℕ} (hn : n ≤ 2^u) :
    P.g n ≤ (u:ℝ)*(2/t)*P.cost r D t :=
  (P.g_mono hn).trans (z.g_powers hu le_rfl)

end Setup
end Projections.Many
