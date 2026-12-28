import Projections.WordOutputMatrix
import Projections.WordOutputMask
import Projections.ManyOutputBridge

/-! # Independent arrays and differences of scalar actions -/

noncomputable section
namespace Projections.WordOutput
open SlopesFinite SlopesFinite.State ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
open Polar Many
attribute [local instance] State.finite

variable (P : Sample) (J : Type) [Fintype J] [DecidableEq J]

/-- One independent draw of the second marginal in each matrix coordinate. -/
def cube : State (J → P.V) where
  Ω := J → P.Ω
  finite := inferInstance
  S := J → P.S
  law := piLaw (fun _ : J => P.law)
  value w i := P.Y (w i)
  side w i := P.side (w i)

theorem cube_h : (cube P J).h = (Fintype.card J:ℝ)*P.B.h := by
  have he := Joint.H_pi P.law (fun _ : J => P.Y) P.side
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  exact he

def twinDiff (s : ℚ) (w : P.twin) := s • P.Y w.1 - P.Y w.2

private theorem cube_pair (s : ℚ) :
    let U := cube P J
    H (prod U.law U.law) (fun w => s • U.value w.1 - U.value w.2) (split U.side U.side) =
      (Fintype.card J:ℝ)*H P.twinLaw (twinDiff P s) P.twinSide := by
  let U := cube P J
  let e : (J → P.twin) ≃ U.Ω × U.Ω :=
    Equiv.arrowProdEquivProdArrow J (fun _ => P.Ω) (fun _ => P.Ω)
  have he := Joint.H_pi P.twinLaw (fun _ : J => twinDiff P s) P.twinSide
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  dsimp only
  symm
  apply he.symm.trans
  apply H_congr _ _ e
  · intro w
    change (∏ i : J, P.law.wt (w i).1 * P.law.wt (w i).2) =
      (∏ i : J, P.law.wt (w i).1) * ∏ i : J, P.law.wt (w i).2
    rw [Finset.prod_mul_distrib]
  · intro i j
    change (fun t => P.twinSide (i t)) = (fun t => P.twinSide (j t)) ↔
      ((fun t => P.side (i t).1),(fun t => P.side (i t).2)) =
        ((fun t => P.side (j t).1),(fun t => P.side (j t).2))
    simp only [Sample.twinSide,split,funext_iff,Prod.mk.injEq,forall_and]
  · intro i j _
    rfl

theorem scalar_distance {p q s : ℚ} (hq : q ≠ 0) (he : p = q*s) :
    dist (cube P J) (act (p • (1 : Matrix J J ℚ))) (act (q • (1 : Matrix J J ℚ))) =
      (Fintype.card J:ℝ)*(H P.twinLaw (twinDiff P s) P.twinSide - P.B.h) := by
  let U := cube P J
  have hg : H (prod U.law U.law)
      (fun w => p • U.value w.1 - q • U.value w.2) (split U.side U.side) =
      H (prod U.law U.law) (fun w => s • U.value w.1 - U.value w.2) (split U.side U.side) := by
    apply H_recode
    intro i j _
    rw [he,mul_smul,mul_smul,←smul_sub,←smul_sub]
    exact (smul_right_injective _ hq).eq_iff
  unfold dist
  simp only [act_scalar]
  rw [mul_sub,cube_h]
  exact congrArg (· - _) (hg.trans (cube_pair P J s))

end Projections.WordOutput
