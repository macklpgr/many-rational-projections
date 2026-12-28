import Projections.LimitPivot

/-! # Sign-symmetric labeled pairs for many inputs -/
noncomputable section
open SlopesFinite ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
namespace Projections.Many
open Polar Limit

structure Sample where
  V : Type
  add : AddCommGroup V
  moduleQ : letI := add; Module ℚ V
  Ω : Type
  finite : Fintype Ω
  S : Type
  law : @Law Ω finite
  side : Ω → S
  X : Ω → V
  Y : Ω → V
  neg : @Relabel Ω S finite law side
  negX : letI := add; ∀ w, X (neg.e w) = - X w
  negY : letI := add; ∀ w, Y (neg.e w) = - Y w

attribute [instance] Sample.add Sample.moduleQ Sample.finite
attribute [local instance] State.finite

namespace Sample
variable (P : Sample)
def A : State P.V := ⟨P.Ω,P.finite,P.S,P.law,P.X,P.side⟩
def B : State P.V := ⟨P.Ω,P.finite,P.S,P.law,P.Y,P.side⟩
def joint := H P.law (pair P.X P.Y) P.side
def M := P.joint / 2
def C := 2*(plus P.A P.B).h - P.joint
def R (n : ℕ) := (copies P.A n).h + (copies P.B n).h - P.joint
def g (n : ℕ) := (copies P.A n).h + (copies P.B n).h - (P.A.h + P.B.h)
def target (p q : ℚ) := H P.law (fun w => q • P.X w + p • P.Y w) P.side
def D (r : ℚ) := P.B.h + P.target r 1 - P.joint
def avg {k : ℕ} (r : Fin k → ℚ) := (∑ i, P.D (r i)) / (k:ℝ)
abbrev coarse (n : ℕ) : Sample where
  V := P.V
  add := inferInstance
  moduleQ := inferInstance
  Ω := Fin n → P.Ω
  finite := inferInstance
  S := Fin n → P.S
  law := repeatLaw P.law n
  side := vector P.side n
  X := total P.X n
  Y := total P.Y n
  neg := liftRelabel P.neg n
  negX w := (Finset.sum_congr rfl (fun i _ => P.negX (w i))).trans (Finset.sum_neg_distrib _)
  negY w := (Finset.sum_congr rfl (fun i _ => P.negY (w i))).trans (Finset.sum_neg_distrib _)
end Sample

def coeff {k : ℕ} (r : Fin k → ℚ) (p : Fin k → ℤ) : ℚ := ∑ i, (p i:ℚ)*r i

end Projections.Many
