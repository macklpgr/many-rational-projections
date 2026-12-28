/- Entropy-preserving identifications of independent sums. -/
import Projections.PolarLaw

namespace Projections.Polar
open SlopesFinite SlopesFinite.State ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section
attribute [local instance] State.finite

variable {G : Type} [AddCommGroup G] {U V W : State G}

def flip (i : Iso U V) : Iso V U where
  e := i.e.symm
  mass w := by simpa using (i.mass (i.e.symm w)).symm
  val w := by simpa using (i.val (i.e.symm w)).symm
  cells v w := by simpa using (i.cells (i.e.symm v) (i.e.symm w)).symm

def comp (i : Iso U V) (j : Iso V W) : Iso U W where
  e := i.e.trans j.e
  mass w := (i.mass w).trans (j.mass (i.e w))
  val w := (i.val w).trans (j.val (i.e w))
  cells v w := (i.cells v w).trans (j.cells (i.e v) (i.e w))

def refl (U : State G) : Iso U U where
  e := Equiv.refl _
  mass _ := rfl
  val _ := rfl
  cells _ _ := Iff.rfl

def plusCongr {U' V' : State G} (i : Iso U U') (j : Iso V V') :
    Iso (plus U V) (plus U' V') where
  e := i.e.prodCongr j.e
  mass w := congrArg₂ (· * ·) (i.mass w.1) (j.mass w.2)
  val w := congrArg₂ (· + ·) (i.val w.1) (j.val w.2)
  cells v w := by
    change (U.side v.1,V.side v.2) = (U.side w.1,V.side w.2) ↔
      (U'.side (i.e v.1),V'.side (j.e v.2)) = (U'.side (i.e w.1),V'.side (j.e w.2))
    simp only [Prod.mk.injEq,i.cells,j.cells]

def plusComm (U V : State G) : Iso (plus U V) (plus V U) where
  e := Equiv.prodComm _ _
  mass w := mul_comm _ _
  val w := add_comm _ _
  cells v w := by
    change (U.side v.1,V.side v.2) = (U.side w.1,V.side w.2) ↔
      (V.side v.2,U.side v.1) = (V.side w.2,U.side w.1)
    simp [and_comm]

def plusAssoc (U V W : State G) : Iso (plus (plus U V) W) (plus U (plus V W)) where
  e := Equiv.prodAssoc _ _ _
  mass _ := mul_assoc _ _ _
  val _ := add_assoc _ _ _
  cells v w := by
    change ((U.side v.1.1,V.side v.1.2),W.side v.2) = ((U.side w.1.1,V.side w.1.2),W.side w.2) ↔
      (U.side v.1.1,V.side v.1.2,W.side v.2) = (U.side w.1.1,V.side w.1.2,W.side w.2)
    simp [and_assoc]

def plusShuffle (U V W : State G) : Iso (plus (plus U V) W) (plus (plus U W) V) :=
  comp (plusAssoc U V W)
    (comp (plusCongr (refl U) (plusComm V W)) (flip (plusAssoc U W V)))

def copiesSucc (U : State G) (n : ℕ) : Iso (plus (copies U n) U) (copies U (n+1)) :=
  consTensor U (fun _ => AddMonoidHom.id G)

def copiesOne (U : State G) : Iso U (copies U 1) :=
  unitTensor U (fun _ => AddMonoidHom.id G) rfl

def plusEmpty (U V : State G) : Iso (plus U (copies V 0)) U where
  e := ⟨Prod.fst,fun w => (w,Fin.elim0),fun w => Prod.ext rfl (funext (fun i : Fin 0 => Fin.elim0 i)),fun _ => rfl⟩
  mass w := by
    change U.law.wt w.1 * (∏ i : Fin 0, V.law.wt (w.2 i)) = U.law.wt w.1
    simp
  val w := by
    change U.value w.1 + (∑ i : Fin 0, V.value (w.2 i)) = U.value w.1
    simp
  cells v w := by
    change (U.side v.1,(copies V 0).side v.2) = (U.side w.1,(copies V 0).side w.2) ↔
      U.side v.1 = U.side w.1
    rw [Prod.mk.injEq]
    exact and_iff_left (funext (fun i : Fin 0 => Fin.elim0 i))

def copiesAdd (U : State G) (n : ℕ) : ∀ m, Iso (plus (copies U n) (copies U m)) (copies U (n+m))
  | 0 => plusEmpty _ _
  | m+1 =>
    comp (plusCongr (refl _) (flip (copiesSucc U m)))
      (comp (flip (plusAssoc _ _ _))
        (comp (plusCongr (copiesAdd U n m) (refl _)) (copiesSucc _ _)))

def copiesMul (U : State G) (n m : ℕ) : Iso (copies (copies U m) n) (copies U (n*m)) :=
  let e : (Fin n × Fin m) ≃ Fin (n*m) := Fintype.equivOfCardEq (by simp)
  comp (flattenTensor U (fun _ : Fin n => AddMonoidHom.id G) (fun _ : Fin m => AddMonoidHom.id G))
    (relabelTensor U (fun _ => AddMonoidHom.id G) e)

def mixSuccL (U V : State G) (s t : ℕ) :
    Iso (plus (mixture U V s t) U) (mixture U V (s+1) t) :=
  comp (plusShuffle _ _ _) (plusCongr (copiesSucc U s) (refl _))

def mixSuccR (U V : State G) (s t : ℕ) :
    Iso (plus (mixture U V s t) V) (mixture U V s (t+1)) :=
  comp (plusAssoc _ _ _) (plusCongr (refl _) (copiesSucc V t))

def mixDouble (U V : State G) (s t : ℕ) :
    Iso (plus (mixture U V s t) (mixture U V s t)) (mixture U V (2*s) (2*t)) := by
  rw [two_mul,two_mul]
  exact comp (flip (plusAssoc _ _ _)) (comp (plusCongr (plusShuffle _ _ _) (refl _))
    (comp (plusAssoc _ _ _) (plusCongr (copiesAdd _ _ _) (copiesAdd _ _ _))))
end
end Projections.Polar
