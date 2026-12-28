import Projections.JointLi
import Projections.ManyStartRateLimit

/-! # The theorems of the paper in elementary terms

This file restates the results with definitions that can be read without the
rest of the development: finite sets of rational pairs, ordinary cardinalities,
ordinary Shannon entropy, and integer polynomials in several variables. -/

noncomputable section
namespace RationalProjections
open Finset Slopes.Projections Slopes.Information Slopes.Total

/-- `some r` is the projection `(x,y) ↦ x + r*y`, and `none` is `(x,y) ↦ y`. -/
def proj : Option ℚ → ℚ × ℚ → ℚ
  | none, z => z.2
  | some r, z => z.1 + r * z.2

/-- The input directions `0, 1, ∞, r₁, …, r_k`. -/
def inputs (R : List ℚ) : Finset (Option ℚ) :=
  insert none ((insert 0 (insert 1 R.toFinset)).image some)

theorem inputs_nonempty (R : List ℚ) : (inputs R).Nonempty := ⟨none, mem_insert_self ..⟩

/-- Every finite nonempty set of pairs satisfies the projection inequality with power `σ`. -/
def Bounds (R : List ℚ) (s : ℚ) (σ : ℝ) : Prop :=
  ∀ E : Finset (ℚ × ℚ), E.Nonempty →
    ((E.image (proj (some s))).card : ℝ) ≤
      (((inputs R).sup' (inputs_nonempty R) fun r => (E.image (proj r)).card : ℕ) : ℝ) ^ σ

/-- The least power, `SD(R;s)` in the paper. -/
def SD (R : List ℚ) (s : ℚ) : ℝ := sInf {σ | Bounds R s σ}

/-- Shannon entropy (natural logarithm) of `f` under the weights `w`. -/
def entropy {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℚ) : ℝ :=
  -(∑ x ∈ univ.image f, (∑ i, if f i = x then w i else 0) *
      Real.log (∑ i, if f i = x then w i else 0))

/-- The same inequality for the entropies of the projections of a random pair. -/
def EntropyBounds (R : List ℚ) (s : ℚ) (σ : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (z : Ω → ℚ × ℚ) (w : Ω → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      entropy w (proj (some s) ∘ z) ≤
        σ * (inputs R).sup' (inputs_nonempty R) fun r => entropy w (proj r ∘ z)

/-- An integer polynomial of total degree at most `D` with coefficients of size at most `2^D`. -/
def Small {k : ℕ} (P : MvPolynomial (Fin k) ℤ) (D : ℕ) : Prop :=
  P.totalDegree ≤ D ∧ ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2 ^ D

/-- `s = P(R)/Q(R)` with both polynomials small and `Q(R) ≠ 0`. -/
def Represented (R : List ℚ) (s : ℚ) (D : ℕ) : Prop :=
  ∃ P Q : MvPolynomial (Fin R.length) ℤ, Small P D ∧ Small Q D ∧
    Q.eval₂ (Int.castRingHom ℚ) R.get ≠ 0 ∧
    s = P.eval₂ (Int.castRingHom ℚ) R.get / Q.eval₂ (Int.castRingHom ℚ) R.get

/-- `D` is the rational complexity of `s`, the least positive budget. -/
def Complexity (R : List ℚ) (s : ℚ) (D : ℕ) : Prop :=
  IsLeast {d | 0 < d ∧ Represented R s d} D

/-- All values of `2 - SD(R;s)` with `k` distinct extra directions and complexity exactly `D`. -/
def gaps (k D : ℕ) : Set ℝ :=
  {z | ∃ (R : List ℚ) (s : ℚ), R.length = k ∧ R.Nodup ∧ (∀ r ∈ R, r ≠ 0 ∧ r ≠ 1) ∧
    (s ≠ 0 ∧ s ≠ 1 ∧ s ∉ R) ∧ Complexity R s D ∧ z = 2 - SD R s}

/-- `δ(k,D)` in the paper. -/
def gap (k D : ℕ) : ℝ := sInf (gaps k D)

/-! ## Comparison with the definitions used in the proofs -/

theorem proj_eq : proj = Slopes.Information.π := by
  funext r z
  cases r <;> rfl

theorem bounds_iff (R : List ℚ) (s : ℚ) (σ : ℝ) : Bounds R s σ ↔
    ∀ A : Slopes.Points, A.Nonempty →
      ((A.image (Slopes.Information.π (some s))).card : ℝ) ≤ (maximum R A : ℝ) ^ σ := by
  unfold Bounds
  rw [proj_eq]
  exact Iff.rfl

theorem sd_least (R : List ℚ) (s : ℚ) : IsLeast {σ | Bounds R s σ} (Slopes.Total.SD R s) := by
  have h := (least_real R s).1
  have e : {σ | Bounds R s σ} = {σ : ℝ | ∀ A : Slopes.Points, A.Nonempty →
      ((A.image (Slopes.Information.π (some s))).card : ℝ) ≤ (maximum R A : ℝ) ^ σ} :=
    Set.ext fun σ => bounds_iff R s σ
  rw [e]
  convert h

theorem sd_eq (R : List ℚ) (s : ℚ) : SD R s = Slopes.Total.SD R s := (sd_least R s).csInf_eq

/-- The infimum defining `SD` is attained. -/
theorem sd_attained (R : List ℚ) (s : ℚ) : Bounds R s (SD R s) := by
  rw [sd_eq]
  exact (sd_least R s).1

theorem entropy_eq {Ω : Type} [Fintype Ω] (z : Ω → ℚ × ℚ) (w : Ω → ℝ) (r : Option ℚ) :
    entropy w (proj r ∘ z) = projectedEntropy z w r := by
  rw [proj_eq]
  unfold entropy projectedEntropy pointMass
  congr!

/-- Cardinalities and entropies have the same least power. -/
theorem sd_entropy (R : List ℚ) (s : ℚ) : IsLeast {σ | EntropyBounds R s σ} (SD R s) := by
  rw [sd_eq]
  have h := least_real_distributions R s
  simp only [← entropy_eq] at h
  exact h

theorem represented_iff (R : List ℚ) (s : ℚ) (D : ℕ) :
    (0 < D ∧ Represented R s D) ↔ 0 < D ∧ Slopes.Ratio R s D := by
  rw [← quotient_iff]
  exact Projections.Bridge.representsAt_iff

theorem gaps_eq (k D : ℕ) : gaps k D = Slopes.Strips.deficits k D := by
  ext z
  have hc (R : List ℚ) (s : ℚ) : Complexity R s D ↔ Slopes.Total.PositiveComplexity R s D := by
    simp only [Complexity, represented_iff, ← quotient_iff]
    exact least_iff
  simp only [gaps, Slopes.Strips.deficits, Set.mem_ofPred_eq, hc, sd_eq]
  constructor
  · rintro ⟨R, s, h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨R, s, ⟨h₁, h₂, h₃, h₄, h₅⟩, h₆⟩
  · rintro ⟨R, s, ⟨h₁, h₂, h₃, h₄, h₅⟩, h₆⟩
    exact ⟨R, s, h₁, h₂, h₃, h₄, h₅, h₆⟩

/-! ## The theorems -/

/-- Theorem 2, the explicit bounds. -/
theorem explicit_bounds {k D : ℕ} (hk : 0 < k) (hd : 0 < D) :
    1 / (5 + 24 * ((k : ℝ) + 1) * D) ≤ gap k D ∧ gap k D ≤ 1 / (((k : ℝ) + 1) * D + 2) := by
  unfold gap
  rw [gaps_eq]
  refine ⟨?_, Projections.Frame.uniform_upper hk hd⟩
  apply le_csInf
  · obtain ⟨z, hz⟩ := Slopes.Strips.power_nonempty hk hd
    exact ⟨z, Slopes.Strips.power_subset k D hz⟩
  · rintro z ⟨R, s, h, rfl⟩
    have hq := quotient_iff.mpr h.complexity.2.1
    have hr := Projections.Joint.strong_gap (by rw [h.length]; exact hk) hd hq
    rwa [h.length] at hr

/-- Theorem 2, the explicit lower bound for every representation of every target. -/
theorem explicit_pointwise {R : List ℚ} {s : ℚ} {D : ℕ} (hk : 0 < R.length) (hd : 0 < D)
    (h : Represented R s D) :
    1 / (5 + 24 * ((R.length : ℝ) + 1) * D) ≤ 2 - SD R s := by
  rw [sd_eq]
  exact Projections.Joint.strong_gap hk hd (quotient_iff.mpr ((represented_iff R s D).mp ⟨hd, h⟩).2)

/-- Theorem 1, the sharp lower bound for every representation of every target. -/
theorem sharp_pointwise :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : List ℚ) (s : ℚ) (D : ℕ), 0 < D → Represented R s D →
      1 - C * √(Real.log (2 * ((R.length : ℝ) + 1)) / ((R.length : ℝ) + 1)) ≤
        (2 - SD R s) * (((R.length : ℝ) + 1) * D) := by
  obtain ⟨C, hC, h⟩ := Projections.Many.uniform_rate
  refine ⟨C, hC, fun R s D hd hr => ?_⟩
  rw [sd_eq]
  exact h R s D hd ((represented_iff R s D).mp ⟨hd, hr⟩).2

/-- Theorem 1, the asymptotic formula with its error term, for all `k, D ≥ 1`. -/
theorem sharp_rate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k D : ℕ, 0 < k → 0 < D →
      |(k : ℝ) * D * gap k D - 1| ≤ C * √(Real.log (2 * k) / k) := by
  simp only [gap, gaps_eq]
  exact Projections.uniform_coefficient_rate

end RationalProjections
