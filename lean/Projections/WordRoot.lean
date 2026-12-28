import Projections.WordRootRational
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis

/-! # Simultaneous rational roots with a bounded number of signed terms

Two sums of products use disjoint sets of cyclic shift coordinates. A
single cyclotomic extension suffices for both, regardless of how many
terms occur. Its regular representation gives rational matrices after
which one scalar clears the denominators in every phase. -/
open Finset
noncomputable section
namespace Projections.WordRoot

variable {K T I W : Type} [Field K] [Algebra ℚ K] [CharZero K]
  [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
  {v n : ℕ} [NeZero v] {ζ : K}

private theorem rational_power (ρ : K →ₐ[ℚ] Matrix T T ℚ) (d p : ℚ)
    (hζ : IsPrimitiveRoot ζ v) (hv : 0 < v) (idx : Fin n → I) (hi : Function.Injective idx)
    (wt : W → ℚ) (a : Fin n → Fin v → W) (s : Fin n → ℚ)
    (hp : p = ∑ i, s i * ∏ j, wt (a i j)) :
    (d • expand ρ _ (root ζ idx (letter K wt a s))) ^ v =
      (d^v*p) • (1 : Matrix (States I v × T) (States I v × T) ℚ) := by
  rw [smul_pow,←map_pow,root_pow hζ hv idx hi,letter_sum,←hp,expand_scalar,smul_smul]

/-- Uniform in the alphabet, word weights and the two numbers of terms.
Either list may be empty. Zero and repeated terms are allowed. -/
theorem roots (v : ℕ) (hv : 0 < v) :
    ∃ C : ℕ, 0 < C ∧ ∀ {W : Type} (wt : W → ℚ) {n m : ℕ}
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
  let ζ : F := ⟨z,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have hζ : IsPrimitiveRoot ζ v := by
    apply IsPrimitiveRoot.of_map_of_injective (f:=F.val) _ F.val.injective
    exact hz
  have hi : IsIntegral ℚ z := (hz.isIntegral hv).tower_top
  let _ : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hi
  let T := Fin (Module.finrank ℚ F)
  have hT : Nonempty T := ⟨⟨0,Module.finrank_pos⟩⟩
  let ρ : F →ₐ[ℚ] Matrix T T ℚ := Algebra.leftMulMatrix (Module.finBasis ℚ F)
  obtain ⟨d,N,hd,hN,e,he,hf⟩ := clear_entries ρ ζ v
  refine ⟨Fintype.card T*N,Nat.mul_pos (Fintype.card_pos_iff.mpr hT) hN,?_⟩
  intro W wt n m p q a b s t hs ht hp hq
  let I := Fin n ⊕ Fin m
  let l : Fin n → I := Sum.inl
  let r : Fin m → I := Sum.inr
  let f := letter F wt a s
  let g := letter F wt b t
  let H := States I v × T
  have hc := root_comm ζ l r (fun _ _ => Sum.inl_ne_inr) f g
  refine ⟨H,inferInstance,inferInstance,inferInstance,
    d • expand ρ _ (root ζ l f),d • expand ρ _ (root ζ r g),d,hd,
    ((hc.map (expand ρ _)).smul_left d).smul_right d,?_,?_,?_,?_⟩
  · exact rational_power ρ d p hζ hv l Sum.inl_injective wt a s hp
  · exact rational_power ρ d q hζ hv r Sum.inr_injective wt b t hq
  · exact expand_row ρ ζ d e he hf l wt a s hs
  · exact expand_row ρ ζ d e he hf r wt b t ht

end Projections.WordRoot
