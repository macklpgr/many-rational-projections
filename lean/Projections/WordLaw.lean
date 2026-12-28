import Projections.ManyBasic

/-! # The fee for an arbitrary number of rational input directions -/
noncomputable section
namespace Projections.Many
open Polar Limit SlopesFinite ReuseEntropy ReuseEntropy.IndependentBlocks

def letters (R : List ℚ) : Fin (R.length + 1) → ℚ := Fin.cons 1 R.get

def word {k m : ℕ} (r : Fin k → ℚ) (w : Fin m → Fin k) : ℚ :=
  ∏ i, r (w i)

namespace Sample
variable (P : Sample)
def cost {k : ℕ} (r : Fin k → ℚ) (D : ℕ) (t : ℝ) :=
  P.avg r + t * (P.C + P.R 2) + (t/((k:ℝ)*D))*P.joint

def payoff (s : ℚ) := P.target s 1 - P.M

def block {k : ℕ} (r : Fin k → ℚ) (m N : ℕ) : ℝ :=
  let J := (Fin m → Fin k) × Fin N
  H (piLaw (fun _ : J => P.law))
    (fun w => ∑ i : J, word r i.1 • P.Y (w i))
    (fun w => fun i : J => P.side (w i))
end Sample
end Projections.Many
