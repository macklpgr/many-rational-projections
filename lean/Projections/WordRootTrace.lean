import Projections.WordRoot
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # A quantitative bound on the restriction of scalars

The trace form gives a system of rational linear equations with integral
entries bounded by the field degree. Cramer's rule clears a common
denominator and bounds the new coefficients. -/
open Finset Algebra Matrix Polynomial
open scoped IntermediateField
noncomputable section
namespace Projections.WordRoot

variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
variable {v : ℕ} {ζ : K}

private theorem trace_bound (hv : 0 < v) {x : K} (hx : x^v = 1) :
    ‖algebraMap ℚ ℂ (Algebra.trace ℚ K x)‖ ≤ (Module.finrank ℚ K : ℝ) := by
  let P := (minpoly ℚ x).map (algebraMap ℚ ℂ)
  have hd : minpoly ℚ x ∣ (X^v-C 1 : ℚ[X]) := minpoly.dvd ℚ x (by simp [hx])
  have he : P ∣ (X^v-C 1 : ℂ[X]) := by
    simpa [P] using Polynomial.map_dvd (algebraMap ℚ ℂ) hd
  have h₁ := X_pow_sub_one_splits (Complex.isPrimitiveRoot_exp v hv.ne')
  have hP : P.Splits := h₁.of_dvd (X_pow_sub_C_ne_zero hv _) he
  have hroot (y : ℂ) (hy : y ∈ P.roots) : ‖y‖ = 1 := by
    have h : (X^v-C 1 : ℂ[X]).IsRoot y := (isRoot_of_mem_roots hy).dvd he
    have h' : y^v = 1 := by simpa [IsRoot.def,sub_eq_zero] using h
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hv.ne').mp
    rw [←norm_pow,h',norm_one,one_pow]
  have hs : ‖P.roots.sum‖ ≤ (P.natDegree:ℝ) := by
    have hm := norm_multiset_sum_le P.roots
    have hc : P.roots.map (fun y => ‖y‖) = P.roots.map (fun _ => (1:ℝ)) :=
      Multiset.map_congr rfl hroot
    rw [hc] at hm
    simpa [hP.natDegree_eq_card_roots] using hm
  rw [trace_eq_sum_roots hP,aroots_def,nsmul_eq_mul,norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
  unfold P
  rw [Polynomial.natDegree_map,←IntermediateField.adjoin.finrank
    (IsIntegral.of_finite ℚ x),mul_comm,←Nat.cast_mul,Module.finrank_mul_finrank]

private theorem integral_trace (hζ : IsPrimitiveRoot ζ v) (hv : 0 < v) (l : ℕ) :
    ∃ z : ℤ, Algebra.trace ℚ K (ζ^l) = (z:ℚ) ∧ z.natAbs ≤ Module.finrank ℚ K := by
  have h : IsIntegral ℤ (Algebra.trace ℚ K (ζ^l)) :=
    Algebra.isIntegral_trace ((hζ.isIntegral hv).pow l)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  have hz' : Algebra.trace ℚ K (ζ^l) = (z:ℚ) := by simpa using hz.symm
  refine ⟨z,hz',?_⟩
  have hu : (ζ^l)^v = 1 := by rw [←pow_mul,mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
  have he := trace_bound hv hu
  rw [hz',map_intCast,Complex.norm_intCast] at he
  have he' : |z| ≤ (Module.finrank ℚ K:ℤ) := by exact_mod_cast he
  rw [←Int.natCast_natAbs] at he'
  exact_mod_cast he'

private theorem integral_det {t : ℕ} (A : Matrix (Fin t) (Fin t) ℚ)
    (h : ∀ i j, ∃ z : ℤ, A i j = (z:ℚ) ∧ z.natAbs ≤ t) :
    ∃ z : ℤ, A.det = (z:ℚ) ∧ z.natAbs ≤ (t^t)*(t^t) := by
  choose f hf hg using h
  let M : Matrix (Fin t) (Fin t) ℤ := Matrix.of f
  have he : A = (Int.castRingHom ℚ).mapMatrix M := by ext i j;exact hf i j
  refine ⟨M.det,?_,?_⟩
  · rw [he,←RingHom.map_det]
    rfl
  · rw [Matrix.det_apply']
    apply (Int.natAbs_sum_le ..).trans
    apply le_trans (sum_le_card_nsmul _ _ (t^t) ?_)
    · rw [card_univ,Fintype.card_perm,Fintype.card_fin,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow t)
    intro σ _
    rw [Int.natAbs_mul,Int.cast_id,Int.units_natAbs,one_mul]
    have hp : (∏ i, M (σ i) i).natAbs = ∏ i, (M (σ i) i).natAbs := by
      let φ : ℤ →* ℕ := ⟨⟨Int.natAbs, rfl⟩,Int.natAbs_mul⟩
      exact map_prod φ (fun i => M (σ i) i) _
    rw [hp]
    simpa using prod_le_prod' (s:=univ) (f:=fun i => (M (σ i) i).natAbs)
      (g:=fun _ => t) (fun i _ => hg _ _)

omit [FiniteDimensional ℚ K] in
private theorem coord_det (pb : PowerBasis ℚ K) (x : K) (i : Fin pb.dim) :
    (traceMatrix ℚ pb.basis).det * pb.basis.repr x i =
      ((traceMatrix ℚ pb.basis).updateCol i (fun j => Algebra.trace ℚ K (x*pb.basis j))).det := by
  rw [←cramer_apply,cramer_eq_adjugate_mulVec,←traceMatrix_of_basis_mulVec,
    mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  rfl

theorem bounded_matrix (pb : PowerBasis ℚ K) (hζ : IsPrimitiveRoot pb.gen v) (hv : 0 < v) :
    ∃ d : ℚ, d ≠ 0 ∧ ∀ (l : ℕ) (i j : Fin pb.dim), ∃ z : ℤ,
      d * Algebra.leftMulMatrix pb.basis (pb.gen^l) i j = (z:ℚ) ∧
      z.natAbs ≤ (pb.dim^pb.dim)*(pb.dim^pb.dim) := by
  let d := (traceMatrix ℚ pb.basis).det
  have hd : d ≠ 0 := by
    unfold d
    rw [traceMatrix_of_basis,←LinearMap.BilinForm.nondegenerate_iff_det_ne_zero]
    exact traceForm_nondegenerate _ _
  refine ⟨d,hd,?_⟩
  intro l i j
  simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  unfold d
  have hh : (lmul ℚ K (pb.gen^l)) (pb.basis j) = pb.gen^l * pb.basis j := rfl
  rw [hh,coord_det]
  apply integral_det
  intro a b
  rw [updateCol_apply]
  split
  · rw [pb.basis_eq_pow,pb.basis_eq_pow,←pow_add,←pow_add]
    simpa only [pb.finrank] using integral_trace hζ hv _
  · rw [traceMatrix_apply,traceForm_apply,pb.basis_eq_pow,pb.basis_eq_pow,←pow_add]
    simpa only [pb.finrank] using integral_trace hζ hv _

end Projections.WordRoot
