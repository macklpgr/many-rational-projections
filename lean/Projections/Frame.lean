import ProjectionBounds
import Mathlib.Tactic.LinearCombination

/-! # An affine family of projective frames -/
open Finset
noncomputable section
namespace Projections.Frame

variable {R : Type*} [CommRing R]
def a (t : R) := t^2
def b (t : R) := t^2 + t + 1
def p (t : R) (i : ℕ) := t^2 - (i+2 : ℕ)
def q (t : R) (i : ℕ) := b t + (i+2 : ℕ)*t
def W (k D : ℕ) (t : R) := a t ^ D * ∏ i ∈ range k, q t i ^ D
def V (k D : ℕ) (t : R) :=
  b t ^ D * ∑ i ∈ range k, p t i ^ D * ∏ j ∈ (range k).erase i, q t j ^ D
def U (k D : ℕ) (t : R) :=
  b t * (W k D t + V k D t) * t - a t * (2*W k D t + V k D t)
def Z (k D : ℕ) (t : R) :=
  b t * (W k D t + V k D t) + a t * (2*W k D t + V k D t) * t
def S (k D : ℕ) := 2*(k+1)*D + 3
def r (t : ℕ) (i : ℕ) : ℚ := b (t:ℚ) * p (t:ℚ) i / (a (t:ℚ) * q (t:ℚ) i)
def slopes (k t : ℕ) := (List.range k).map (r t)
def target (k D t : ℕ) : ℚ := (2*W k D (t:ℚ) + V k D (t:ℚ)) / (W k D (t:ℚ) + V k D (t:ℚ))
def Witness (k D t C : ℕ) : Prop :=
  ∀ x y : ℤ, U k D (t:ℚ) * x + Z k D (t:ℚ) * y = 0 → x ≠ 0 →
    t ^ S k D ≤ C * x.natAbs
end Projections.Frame
