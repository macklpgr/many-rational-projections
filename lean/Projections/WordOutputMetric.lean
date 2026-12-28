import Projections.PolarRepeated
import Projections.PolarInfo

/-! # Entropy triangle for injective images

Both arguments are functions of independent draws of one labeled law.
Subtracting the base entropy makes the triangle exact without requiring
any choice of a probability space beyond finite products. -/

noncomputable section
namespace Projections.WordOutput
open SlopesFinite SlopesFinite.State SlopesFinite.Recover ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
open Polar
attribute [local instance] State.finite

variable {G : Type} [AddCommGroup G] (U : State G)

/-- Entropy cost of the difference of two independent images. -/
def dist (a b : G → G) : ℝ :=
  H (prod U.law U.law) (fun w => a (U.value w.1) - b (U.value w.2)) (split U.side U.side) - U.h

theorem dist_nonneg (a b : G → G) (hb : Function.Injective b) :
    0 ≤ dist U a b := by
  let V : State G := ⟨U.Ω,U.finite,U.S,U.law,fun i => -b (U.value i),U.side⟩
  let W : State G := ⟨U.Ω,U.finite,U.S,U.law,a ∘ U.value,U.side⟩
  have hv : V.h = U.h := by
    apply H_recode
    intro i j _
    exact neg_inj.trans hb.eq_iff
  rw [dist,sub_nonneg]
  simp only [sub_eq_add_neg]
  exact hv.symm.trans_le ((plus_ge V W).trans_eq (h_Iso (plusComm V W)))

theorem dist_map (a b c : G → G) (hc : Function.Injective c)
    (hd : ∀ x y, c (x-y) = c x - c y) :
    dist U (c ∘ a) (c ∘ b) = dist U a b := by
  unfold dist
  congr 1
  apply H_recode
  intro i j _
  simp only [Function.comp_apply,←hd,hc.eq_iff]

set_option maxHeartbeats 800000 in
theorem dist_triangle (a b c : G → G) (hb : Function.Injective b) :
    dist U a c ≤ dist U a b + dist U b c := by
  let q := prod U.law U.law
  let d := split U.side U.side
  let p := prod q U.law
  let s := split d U.side
  let D := Prod.fst (α:=U.Ω × U.Ω) (β:=U.Ω)
  let T := fun i : (U.Ω × U.Ω) × U.Ω => a (U.value i.1.1) - c (U.value i.1.2)
  let Z := fun i : (U.Ω × U.Ω) × U.Ω => U.value i.2
  let L := fun i : (U.Ω × U.Ω) × U.Ω => a (U.value i.1.1) - b (U.value i.2)
  let R := fun i : (U.Ω × U.Ω) × U.Ω => b (U.value i.2) - c (U.value i.1.2)
  have hsum (i) : T i = L i + R i := by unfold T L R; abel
  have hdec := decoder p (pair L R) Z T D s
    (by
      intro i j _ h
      obtain ⟨hl,hr⟩ := Prod.mk.inj h
      rw [hsum,hsum,hl,hr])
    (by
      intro i j _ h
      change i.1 = j.1 at h
      unfold T
      rw [h])
    (by
      intro i j _ h h'
      change i.1 = j.1 at h
      have hl : L i = L j := congrArg Prod.fst h'
      unfold L at hl
      rw [h] at hl
      exact hb (sub_right_inj.mp hl))
  have hz : H p Z (pair s D) = U.h := by
    trans H p Z (split (pair d id) U.side)
    · apply H_side
      intro i j
      simp [s,D,pair,split]; tauto
    exact H_right _ _ _ _ _
  let idU : DrawMap U.law U.side U.law U.side := ⟨id,fun _ => rfl,fun _ _ h => h⟩
  have ht : H p T s = H q (fun i => a (U.value i.1) - c (U.value i.2)) d :=
    H_left q U.law (fun i => a (U.value i.1) - c (U.value i.2)) d U.side
  have hl : H p L s ≤ H q (fun i => a (U.value i.1) - b (U.value i.2)) d :=
    ((DrawMap.left U.law U.side U.law U.side).both idU).bound
      (fun w => a (U.value w.1) - b (U.value w.2))
  let rwS := (DrawMap.right U.law U.side U.law U.side).both idU
  have hr : H p R s ≤ H q (fun i => b (U.value i.1) - c (U.value i.2)) d := by
    have hu := rwS.bound (fun w => b (U.value w.2) - c (U.value w.1))
    apply hu.trans_eq
    apply H_congr _ _ (Equiv.prodComm _ _)
    · intro i
      exact mul_comm _ _
    · intro i j
      simp [d,split,and_comm]
    · intro i j _
      rfl
  have h := hdec.trans ((H_subadd p (conditioning p) L R s).trans (add_le_add hl hr))
  rw [hz,ht] at h
  unfold dist
  unfold q d at h
  linarith only [h]

end Projections.WordOutput
