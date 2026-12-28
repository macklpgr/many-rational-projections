import Projections.ManyOutputMask

/-! # A three-observation bound for one affine input

The observations W+X, U+Y and X+rY determine W+rU. Given the independent
pair (W,U), they retain the entire joint entropy of (X,Y). This avoids a
division by r and also applies to a zero input slope.
-/

noncomputable section
namespace Projections.Many.Sample
open SlopesFinite SlopesFinite.State SlopesFinite.Recover ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
open Polar
attribute [local instance] State.finite

private theorem reveal {A B G C S : Type} [Fintype A] [Fintype B]
    (p : Law A) (q : Law B) (s : A → S) (c : B → C) (x : B → G) :
    H (prod p q) (fun i => x i.2) (pair (split s c) Prod.fst) = H q x c := by
  trans H (prod p q) (fun i => x i.2) (split (pair s id) c)
  · apply H_side
    intro i j
    simp [pair,split]; tauto
  exact H_right _ _ _ _ _

variable (P : Sample)

def dilate {G : Type} [AddCommGroup G] [Module ℚ G] (U : State G) (r : ℚ) : State G :=
  obs U.law U.side (fun i => r • U.value i)

set_option maxHeartbeats 800000 in
theorem bridge (U W : State P.V) (r : ℚ) :
    (plus (dilate U r) W).h + P.joint ≤
    (plus W P.A).h + (plus U P.B).h + P.target r 1 := by
  let q := prod U.law W.law
  let d := split U.side W.side
  let p := prod q P.law
  let s := split d P.side
  let D := Prod.fst (α:=U.Ω × W.Ω) (β:=P.Ω)
  let x := fun w : U.Ω × W.Ω => r • U.value w.1 + W.value w.2
  let T := x ∘ D
  let Z := fun i : (U.Ω × W.Ω) × P.Ω => pair P.X P.Y i.2
  let L := fun i : (U.Ω × W.Ω) × P.Ω => W.value i.1.2 + P.X i.2
  let R := fun i : (U.Ω × W.Ω) × P.Ω => U.value i.1.1 + P.Y i.2
  let K := fun i : (U.Ω × W.Ω) × P.Ω => P.X i.2 + r • P.Y i.2
  have he (i) : T i = L i + r • R i - K i := by
    change r • U.value i.1.1 + W.value i.1.2 =
      (W.value i.1.2+P.X i.2) + r • (U.value i.1.1+P.Y i.2) - (P.X i.2+r • P.Y i.2)
    rw [smul_add]
    abel
  have hdec := decoder p (pair (pair L R) K) Z T D s
    (by
      intro i j _ h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      obtain ⟨hl,hr⟩ := Prod.mk.inj h₁
      rw [he,he,hl,hr,h₂])
    (by intro i j _ h; exact congrArg x h)
    (by
      intro i j _ hd h
      have hl : L i = L j := congrArg (Prod.fst ∘ Prod.fst) h
      have hr : R i = R j := congrArg (Prod.snd ∘ Prod.fst) h
      change i.1 = j.1 at hd
      unfold L at hl
      unfold R at hr
      rw [hd] at hl hr
      exact Prod.ext (add_left_cancel hl) (add_left_cancel hr))
  have ht : H p T s = (plus (dilate U r) W).h := H_left q P.law x d P.side
  have hz : H p Z (pair s D) = P.joint := reveal q P.law d P.side (pair P.X P.Y)
  let idP : DrawMap P.law P.side P.law P.side := ⟨id,fun _ => rfl,fun _ _ h => h⟩
  have hl : H p L s ≤ (plus W P.A).h :=
    ((DrawMap.right U.law U.side W.law W.side).both idP).bound
      (fun w => W.value w.1 + P.X w.2)
  have hr : H p R s ≤ (plus U P.B).h :=
    ((DrawMap.left U.law U.side W.law W.side).both idP).bound
      (fun w => U.value w.1 + P.Y w.2)
  have hk : H p K s = P.target r 1 := by
    unfold target
    simp only [one_smul]
    exact H_right q P.law (fun w => P.X w + r • P.Y w) d P.side
  rw [ht,hz] at hdec
  exact hdec.trans ((H_subadd p (conditioning p) (pair L R) K s).trans
    (add_le_add ((H_subadd p (conditioning p) L R s).trans (add_le_add hl hr)) hk.le))

/-- Pass from a possibly dependent target to a pair of independent copies
of the second marginal. -/
theorem decouple (a b : ℚ) :
    P.target a b + P.B.h ≤ (plus P.A P.B).h +
      H P.twinLaw (fun i => a • P.Y i.1 - b • P.Y i.2) P.twinSide := by
  let F := fun i => b • P.X i + a • P.Y i
  let T := fun i : P.twin => F i.1
  let L := fun i : P.twin => P.X i.1 + P.Y i.2
  let R := fun i : P.twin => a • P.Y i.1 - b • P.Y i.2
  let Z := fun i : P.twin => P.Y i.2
  let D := Prod.fst (α:=P.Ω) (β:=P.Ω)
  have he (i) : T i = b • L i + R i := by
    unfold T F L R
    rw [smul_add]
    abel
  have h := decoder P.twinLaw (pair L R) Z T D P.twinSide
    (by
      intro i j _ e
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
      rw [he,he,h₁,h₂])
    (by intro i j _ e; exact congrArg F e)
    (by
      intro i j _ hd hc
      have h₁ : L i = L j := congrArg Prod.fst hc
      change i.1 = j.1 at hd
      unfold L at h₁
      rw [hd] at h₁
      exact add_left_cancel h₁)
  have ht : H P.twinLaw T P.twinSide = P.target a b :=
    H_left P.law P.law F P.side P.side
  have hz : H P.twinLaw Z (pair P.twinSide D) = P.B.h :=
    reveal P.law P.law P.side P.side P.Y
  rw [ht,hz] at h
  exact h.trans (H_subadd _ (conditioning _) L R P.twinSide)

end Projections.Many.Sample
