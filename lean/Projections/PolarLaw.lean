/- Labeled zero-sum triples for the three-input asymptotic. -/
import Projections.JointNoise

namespace Projections.Polar
open SlopesFinite ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section

/-- A relabeling preserves fibers of the side information. -/
structure Relabel {A S : Type} [Fintype A] (p : Law A) (s : A → S) where
  e : A ≃ A
  mass : ∀ w, p.wt (e w) = p.wt w
  cells : ∀ v w, s (e v) = s (e w) ↔ s v = s w

structure Triple where
  V : Type
  add : AddCommGroup V
  Ω : Type
  finite : Fintype Ω
  S : Type
  law : @Law Ω finite
  side : Ω → S
  X : Ω → V
  Y : Ω → V
  Z : Ω → V
  zero : letI := add; ∀ w, X w + Y w + Z w = 0
  xy : @Relabel Ω S finite law side
  xyX : ∀ w, X (xy.e w) = Y w
  xyY : ∀ w, Y (xy.e w) = X w
  xyZ : ∀ w, Z (xy.e w) = Z w
  yz : @Relabel Ω S finite law side
  yzX : ∀ w, X (yz.e w) = X w
  yzY : ∀ w, Y (yz.e w) = Z w
  yzZ : ∀ w, Z (yz.e w) = Y w
  neg : @Relabel Ω S finite law side
  negX : letI := add; ∀ w, X (neg.e w) = -X w
  negY : letI := add; ∀ w, Y (neg.e w) = -Y w
  negZ : letI := add; ∀ w, Z (neg.e w) = -Z w

attribute [instance] Triple.finite Triple.add
attribute [local instance] State.finite

variable {G : Type} [AddCommGroup G]

def copies (U : State G) (n : ℕ) : State G where
  Ω := Fin n → U.Ω
  finite := inferInstance
  S := Fin n → U.S
  law := piLaw (fun _ : Fin n => U.law)
  value w := ∑ i, U.value (w i)
  side w i := U.side (w i)

def plus (U V : State G) : State G := State.sum (AddMonoidHom.id G) U V
def mixture (U V : State G) (s t : ℕ) : State G := plus (copies U s) (copies V t)
def overlap (U : State G) (t : ℕ) : ℝ :=
  let W := copies U t
  I (prod U.law (prod W.law W.law)) (fun w => U.value w.1 + W.value w.2.1)
    (fun w => U.value w.1 + W.value w.2.2) (split U.side (split W.side W.side))

def square (U : State G) (n : ℕ) : ℝ :=
  let W := copies U n
  let q := piLaw (fun _ : Fin n => W.law)
  let row := fun w : Fin n → W.Ω => fun i => ∑ j, U.value (w j i)
  let col := fun w : Fin n → W.Ω => fun j => W.value (w j)
  let side := fun w : Fin n → W.Ω => fun j => W.side (w j)
  I q row col (pair side (fun w => ∑ j, col w j))

namespace Triple
variable (T : Triple)
def base : State T.V := ⟨T.Ω,T.finite,T.S,T.law,T.Y,T.side⟩
def tag : State T.V := ⟨T.Ω,T.finite,T.S × T.V,T.law,T.Y,pair T.side T.X⟩
def M := H T.law T.Y T.side
def joint := H T.law (pair T.X T.Y) T.side
def D := 2*T.M-T.joint
def g (n : ℕ) := (copies T.base n).h - T.M
def mix (s t : ℕ) := (mixture T.base T.tag s t).h - T.M
def target (a b : ℤ) := H T.law (fun w => b • T.X w + a • T.Y w) T.side
end Triple
end
end Projections.Polar
