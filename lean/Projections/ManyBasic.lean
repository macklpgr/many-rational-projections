import Projections.ManyLaw

/-! # Iid gains and nonnegative charges -/
noncomputable section
open SlopesFinite ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
namespace Projections.Many
open Polar
attribute [local instance] State.finite
variable {G : Type} [AddCommGroup G] (U : State G)

lemma iid_mono : Monotone (fun n => (copies U n).h) :=
  monotone_nat_of_le_succ fun n =>
    (plus_ge _ _).trans_eq (State.h_Iso (copiesSucc U n))

lemma iid_concave : Antitone (fun n => (copies U (n+1)).h - (copies U n).h) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [← State.h_Iso (copiesSucc U (n+1)), ← State.h_Iso (copiesSucc U n),
      ← State.h_Iso (plusCongr (copiesSucc U n) (refl U))]
  exact reduce_gain _ _ _

namespace Sample
variable (P : Sample)

lemma joint_le : P.joint ≤ P.A.h + P.B.h :=
  H_subadd P.law (conditioning _) P.X P.Y P.side

lemma D_nonneg (r : ℚ) : 0 ≤ P.D r := by
  let f := fun w => (1:ℚ) • P.X w + r • P.Y w
  have e : P.joint = H P.law (pair P.Y f) P.side := by
    apply H_recode
    intro v w _
    simp only [pair,f,Prod.mk.injEq,one_smul]
    constructor
    · rintro ⟨hx,hy⟩; exact ⟨hy,by rw [hx,hy]⟩
    · rintro ⟨hy,hx⟩
      rw [hy] at hx
      exact ⟨add_right_cancel hx,hy⟩
  exact sub_nonneg.mpr (e.le.trans (H_subadd P.law (conditioning _) P.Y f P.side))

lemma avg_nonneg {k : ℕ} (r : Fin k → ℚ) : 0 ≤ P.avg r :=
  div_nonneg (Finset.sum_nonneg (fun i _ => P.D_nonneg _)) (by positivity)

lemma plus_A : P.A.h ≤ (plus P.A P.B).h := plus_ge _ _
lemma plus_B : P.B.h ≤ (plus P.A P.B).h :=
  (plus_ge _ _).trans_eq (State.h_Iso (plusComm P.B P.A))

lemma C_nonneg : 0 ≤ P.C := by
  unfold C
  linarith only [P.joint_le,P.plus_A,P.plus_B]

lemma g_one : P.g 1 = 0 := by
  unfold g
  rw [← State.h_Iso (copiesOne P.A),← State.h_Iso (copiesOne P.B),sub_self]

lemma g_mono : Monotone P.g :=
  fun _ _ e => sub_le_sub (add_le_add (iid_mono P.A e) (iid_mono P.B e)) le_rfl

lemma g_concave : Antitone (fun n => P.g (n+1) - P.g n) := by
  intro a b h
  unfold g
  have h₁ := iid_concave P.A h
  have h₂ := iid_concave P.B h
  dsimp only at h₁ h₂
  linarith only [h₁,h₂]

lemma g_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ P.g n := P.g_one.ge.trans (P.g_mono hn)

lemma g_bound {n : ℕ} (hn : 0 < n) : P.g n ≤ ((n:ℝ)-1)*P.g 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp [P.g_one]
  | succ n hn ih =>
    have h : P.g (n+1) - P.g n ≤ P.g 2 - P.g 1 := P.g_concave hn
    rw [P.g_one] at h
    push_cast
    linarith only [ih,h]

lemma R_eq (n : ℕ) : P.R n = P.g n + (P.A.h+P.B.h-P.joint) := by
  unfold R g
  ring

lemma R_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ P.R n := by
  rw [R_eq]
  exact add_nonneg (P.g_nonneg hn) (sub_nonneg.mpr P.joint_le)

lemma charge_bound {n : ℕ} (hn : 0 < n) :
    P.C + P.R n ≤ (n:ℝ) * (P.C + P.R 2) := by
  rw [R_eq,R_eq]
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₀ := mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg P.C_nonneg (sub_nonneg.mpr P.joint_le))
  linarith only [h₀,P.g_bound hn,P.g_nonneg (show 0 < 2 by decide)]

lemma coarse_gain (n m : ℕ) :
    (P.coarse n).g m = P.g (m*n) - P.g n := by
  have e : (copies (P.coarse n).A m).h = (copies P.A (m*n)).h :=
    State.h_Iso (copiesMul P.A m n)
  have f : (copies (P.coarse n).B m).h = (copies P.B (m*n)).h :=
    State.h_Iso (copiesMul P.B m n)
  unfold g
  rw [e,f]
  change _ - ((copies P.A n).h + (copies P.B n).h) = _
  ring

end Sample
end Projections.Many
