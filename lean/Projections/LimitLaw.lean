import Projections.PolarBasic

/-! The polarized laws. Both branches carry all original side information. -/
noncomputable section
open SlopesFinite ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
namespace Projections.Limit
open Polar
attribute [local instance] State.finite

variable {A S G : Type} [Fintype A] [AddCommGroup G]

def vector (s : A → S) (n : ℕ) : (Fin n → A) → Fin n → S := fun w i => s (w i)
def total (x : A → G) (n : ℕ) : (Fin n → A) → G := fun w => ∑ i, x (w i)
def lastVec (x : A → S) (k : ℕ) : (Fin (k+1) → A) → Fin k → S :=
  fun w i => x (w i.succ)

def repeatLaw (p : Law A) (n : ℕ) : Law (Fin n → A) := piLaw (fun _ => p)

def liftRelabel {p : Law A} {s : A → S} (e : Relabel p s) (n : ℕ) :
    Relabel (repeatLaw p n) (vector s n) where
  e := Equiv.piCongrRight (fun _ => e.e)
  mass w := Finset.prod_congr (rfl : (Finset.univ : Finset (Fin n)) = _) (fun i _ => e.mass (w i))
  cells v w := by
    change (fun i => s (e.e (v i))) = (fun i => s (e.e (w i))) ↔ vector s n v = vector s n w
    simp only [funext_iff,vector,e.cells]

variable (T : Triple)

abbrev coarse (n : ℕ) : Triple where
  V := T.V
  add := inferInstance
  Ω := Fin n → T.Ω
  finite := inferInstance
  S := Fin n → T.S
  law := repeatLaw T.law n
  side := vector T.side n
  X := total T.X n
  Y := total T.Y n
  Z := total T.Z n
  zero w := by simp only [total,← Finset.sum_add_distrib,T.zero,Finset.sum_const_zero]
  xy := liftRelabel T.xy n
  xyX w := Finset.sum_congr rfl (fun i _ => T.xyX (w i))
  xyY w := Finset.sum_congr rfl (fun i _ => T.xyY (w i))
  xyZ w := Finset.sum_congr rfl (fun i _ => T.xyZ (w i))
  yz := liftRelabel T.yz n
  yzX w := Finset.sum_congr rfl (fun i _ => T.yzX (w i))
  yzY w := Finset.sum_congr rfl (fun i _ => T.yzY (w i))
  yzZ w := Finset.sum_congr rfl (fun i _ => T.yzZ (w i))
  neg := liftRelabel T.neg n
  negX w := (Finset.sum_congr rfl (fun i _ => T.negX (w i))).trans (Finset.sum_neg_distrib _)
  negY w := (Finset.sum_congr rfl (fun i _ => T.negY (w i))).trans (Finset.sum_neg_distrib _)
  negZ w := (Finset.sum_congr rfl (fun i _ => T.negZ (w i))).trans (Finset.sum_neg_distrib _)


def extra := pair T.side (pair T.X T.Y)

def extraXY : Relabel T.law (extra T) where
  e := T.xy.e
  mass := T.xy.mass
  cells v w := by simp only [extra,pair,Prod.mk.injEq,T.xy.cells,T.xyX,T.xyY,and_comm]

lemma same_xy_xz (v w : T.Ω) :
    (T.X v = T.X w ∧ T.Z v = T.Z w) ↔ (T.X v = T.X w ∧ T.Y v = T.Y w) := by
  constructor
  · rintro ⟨x,z⟩
    have he := T.zero v
    rw [x,z] at he
    exact ⟨x,add_left_cancel (add_right_cancel (he.trans (T.zero w).symm))⟩
  · rintro ⟨x,y⟩
    have he := T.zero v
    rw [x,y] at he
    exact ⟨x,add_left_cancel (he.trans (T.zero w).symm)⟩

def extraYZ : Relabel T.law (extra T) where
  e := T.yz.e
  mass := T.yz.mass
  cells v w := by simp only [extra,pair,Prod.mk.injEq,T.yz.cells,T.yzX,T.yzY,same_xy_xz]

def extraNeg : Relabel T.law (extra T) where
  e := T.neg.e
  mass := T.neg.mass
  cells v w := by simp only [extra,pair,Prod.mk.injEq,T.neg.cells,T.negX,T.negY,neg_inj]

abbrev fine (k : ℕ) : Triple where
  V := Fin k → T.V
  add := inferInstance
  Ω := Fin (k+1) → T.Ω
  finite := inferInstance
  S := (Fin (k+1) → T.S) × T.V × T.V
  law := repeatLaw T.law (k+1)
  side := extra (coarse T (k+1))
  X := lastVec T.X k
  Y := lastVec T.Y k
  Z := lastVec T.Z k
  zero w := funext fun i => T.zero (w i.succ)
  xy := extraXY (coarse T (k+1))
  xyX w := funext fun i => T.xyX (w i.succ)
  xyY w := funext fun i => T.xyY (w i.succ)
  xyZ w := funext fun i => T.xyZ (w i.succ)
  yz := extraYZ (coarse T (k+1))
  yzX w := funext fun i => T.yzX (w i.succ)
  yzY w := funext fun i => T.yzY (w i.succ)
  yzZ w := funext fun i => T.yzZ (w i.succ)
  neg := extraNeg (coarse T (k+1))
  negX w := funext fun i => T.negX (w i.succ)
  negY w := funext fun i => T.negY (w i.succ)
  negZ w := funext fun i => T.negZ (w i.succ)

end Projections.Limit

