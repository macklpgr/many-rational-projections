import Projections.WordRootTrace

/-! # Quantitative simultaneous rational roots

This uses a trace determinant to make the row overhead in `roots`
explicit. The argument only needs its logarithm to be O(v log(2v)). -/
open Finset
noncomputable section
namespace Projections.WordRoot

private theorem signed_vector {N : ℕ} {q : ℚ}
    (h : ∃ z : ℤ, q = z ∧ z.natAbs ≤ N) :
    ∃ e : Fin N → ℚ, (∀ l, e l = 0 ∨ e l = 1 ∨ e l = -1) ∧ q = ∑ l, e l := by
  obtain ⟨z,rfl,hz⟩ := h
  refine ⟨fun i => if i.val < z.natAbs then (z.sign : ℚ) else 0,?_,?_⟩
  · intro i
    dsimp only
    by_cases h : i.val < z.natAbs
    · rw [if_pos h]
      have he : z.sign = 0 ∨ z.sign = 1 ∨ z.sign = -1 := by
        rcases lt_trichotomy z 0 with h|h|h
        · exact Or.inr (Or.inr (Int.sign_eq_neg_one_of_neg h))
        · simp [h]
        · exact Or.inr (Or.inl (Int.sign_eq_one_of_pos h)) 
      exact_mod_cast he
    · exact Or.inl (if_neg h)
  · rw [Fin.sum_univ_eq_sum_range (fun i => if i < z.natAbs then (z.sign : ℚ) else 0),
      ←sum_filter]
    have h : (range N).filter (fun i => i < z.natAbs) = range z.natAbs := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [h,sum_const,card_range,nsmul_eq_mul,mul_comm]
    have he := congrArg (Int.cast : ℤ → ℚ) (Int.sign_mul_natAbs z).symm
    rw [Int.cast_mul,Int.cast_natCast] at he
    exact he

/-- The cost and the common nonzero scalar are independent of the input
weights and list lengths. The row overhead is at most v^(2v+1). -/
theorem bounded_roots (v : ℕ) (hv : 0 < v) :
    ∃ C : ℕ, 0 < C ∧ C ≤ v^(2*v+1) ∧ ∀ {W : Type} (wt : W → ℚ) {n m : ℕ}
      (p q : ℚ)
      (a : Fin n → Fin v → W) (b : Fin m → Fin v → W)
      (s : Fin n → ℚ) (t : Fin m → ℚ),
      (∀ i, s i = 0 ∨ s i = 1 ∨ s i = -1) →
      (∀ i, t i = 0 ∨ t i = 1 ∨ t i = -1) →
      p = (∑ i, s i * ∏ j, wt (a i j)) →
      q = (∑ i, t i * ∏ j, wt (b i j)) →
      ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H) (_ : Nonempty H)
        (A B : Matrix H H ℚ) (d : ℚ), d ≠ 0 ∧ Commute A B ∧
        A ^ v = (d^v*p) • (1 : Matrix H H ℚ) ∧
        B ^ v = (d^v*q) • (1 : Matrix H H ℚ) ∧
        Row wt A (n*C) ∧ Row wt B (m*C) := by
  classical
  let _ : NeZero v := ⟨hv.ne'⟩
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z v :=
    ⟨_,Complex.isPrimitiveRoot_exp _ hv.ne'⟩
  let F := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  have hi : IsIntegral ℚ z := (hz.isIntegral hv).tower_top
  let _ : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hi
  let pb : PowerBasis ℚ F := IntermediateField.adjoin.powerBasis hi
  let ζ := pb.gen
  have hζ : IsPrimitiveRoot ζ v :=
    IsPrimitiveRoot.of_map_of_injective (f:=F.val) (ζ:=ζ) hz F.val.injective
  have hp : 0 < pb.dim := pb.finrank ▸ Module.finrank_pos (R:=ℚ) (M:=F)
  have ht : pb.dim ≤ v := by
    unfold pb
    rw [IntermediateField.adjoin.powerBasis_dim,←Polynomial.cyclotomic_eq_minpoly_rat hz hv,
      Polynomial.natDegree_cyclotomic]
    exact Nat.totient_le v
  let T := Fin pb.dim
  have hT : Nonempty T := ⟨⟨0,hp⟩⟩
  let ρ := Algebra.leftMulMatrix pb.basis
  let N := (pb.dim^pb.dim)*(pb.dim^pb.dim)
  obtain ⟨d,hd,h⟩ := bounded_matrix pb hζ hv
  have hu (t : Fin v) (i j : T) := signed_vector (N:=N) (h t.val i j)
  choose e he hf using hu
  refine ⟨Fintype.card T*N,Nat.mul_pos (Fintype.card_pos_iff.mpr hT)
    (by unfold N;positivity),?_,?_⟩
  · have hl : pb.dim^pb.dim ≤ v^v :=
      (Nat.pow_le_pow_left ht _).trans (Nat.pow_le_pow_right hv ht)
    unfold T N
    rw [Fintype.card_fin,pow_succ',two_mul,pow_add]
    exact Nat.mul_le_mul ht (Nat.mul_le_mul hl hl)
  intro W wt n m p q a b s t hs ht' hp' hq
  let I := Fin n ⊕ Fin m
  let l : Fin n → I := Sum.inl
  let r : Fin m → I := Sum.inr
  let A := root ζ l (letter F wt a s)
  let B := root ζ r (letter F wt b t)
  have hc : Commute A B := root_comm ζ l r (fun _ _ => Sum.inl_ne_inr) _ _
  refine ⟨States I v × T,inferInstance,inferInstance,inferInstance,
    d • expand ρ _ A,d • expand ρ _ B,d,hd,
    ((hc.map (expand ρ _)).smul_left d).smul_right d,?_,?_,
    expand_row ρ ζ d e he hf l wt a s hs,expand_row ρ ζ d e he hf r wt b t ht'⟩
  · rw [smul_pow,←map_pow,show A^v = _ from root_pow hζ hv l Sum.inl_injective _,
      letter_sum,←hp',expand_scalar,smul_smul]
  · rw [smul_pow,←map_pow,show B^v = _ from root_pow hζ hv r Sum.inr_injective _,
      letter_sum,←hq,expand_scalar,smul_smul]

end Projections.WordRoot
