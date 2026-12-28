import SlopesA3Closed
import AllExponents
import Mathlib.Algebra.BigOperators.Fin

/-! Li's exponent lists, polynomial evaluations, and cardinal exponent agree with
the corresponding data used in the entropy proof. -/
noncomputable section
namespace Projections
open Finset Slopes.Projections Slopes.Information
open scoped Classical

namespace Bridge

variable {k D : ℕ}

private def idx (a : ↥(indices k D)) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => a.val.get (Fin.cast (mem_indices.mp a.property).1.symm i))

private lemma ofFn_get_cast (a : List ℕ) (h : a.length = k) :
    List.ofFn (fun i => a.get (Fin.cast h.symm i)) = a := by
  subst k
  exact List.ofFn_get a

private lemma ofFn_idx (a : ↥(indices k D)) : List.ofFn (idx a) = a.val := by
  exact ofFn_get_cast a.val (mem_indices.mp a.property).1

private lemma idx_injective : Function.Injective (idx (k := k) (D := D)) := by
  intro a b h
  exact Subtype.ext <| by rw [← ofFn_idx a, ← ofFn_idx b, h]

private lemma idx_sum (a : ↥(indices k D)) : (idx a).sum (fun _ e => e) ≤ D := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Fin.sum_ofFn, ofFn_idx]
  exact (mem_indices.mp a.property).2

private lemma zip_pow (f : Fin k → ℚ) (g : Fin k → ℕ) :
    List.ofFn (fun i => f i ^ g i) = List.zipWith (· ^ ·) (List.ofFn f) (List.ofFn g) := by
  apply List.ext_getElem
  · simp
  · intros
    simp

private lemma idx_prod (R : List ℚ) (a : ↥(indices R.length D)) :
    (idx a).prod (fun i e => (R.get i) ^ e) = monoValue R a.val := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Fin.prod_ofFn,
    zip_pow, List.ofFn_get, ofFn_idx]
  rfl

/-- The change of monomial notation is injective even with repeated slopes. -/
theorem poly_of_rep {R : List ℚ} {x : ℚ} (h : Represents R D D x) :
    ∃ P : MvPolynomial (Fin R.length) ℤ, DotLean.SlopeA.boundedPoly P D ∧
      P.eval₂ (Int.castRingHom ℚ) R.get = x := by
  obtain ⟨c,hc,rfl⟩ := h
  let P := ∑ a ∈ (indices R.length D).attach, MvPolynomial.monomial (idx a) (c a.val)
  have support (e) (he : e ∈ P.support) :
      ∃ a : ↥(indices R.length D), idx a = e ∧ P.coeff e = c a.val := by
    have hex : ∃ a : ↥(indices R.length D), idx a = e := by
      by_contra! hn
      apply MvPolynomial.mem_support_iff.mp he
      unfold P
      rw [MvPolynomial.coeff_sum]
      exact sum_eq_zero fun a _ => by rw [MvPolynomial.coeff_monomial, if_neg (hn a)]
    obtain ⟨a,rfl⟩ := hex
    refine ⟨a,rfl,?_⟩
    unfold P
    rw [MvPolynomial.coeff_sum, sum_eq_single_of_mem a (mem_attach ..),
      MvPolynomial.coeff_monomial, if_pos rfl]
    intro b _ hba
    rw [MvPolynomial.coeff_monomial, if_neg (fun h => hba (idx_injective h))]
  refine ⟨P, ⟨?_, ?_⟩, ?_⟩
  · unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro e he
    obtain ⟨a,rfl,_⟩ := support e he
    exact idx_sum a
  · intro e he
    obtain ⟨a,_,ha⟩ := support e he
    rw [ha]
    have h := hc a.val a.property
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  · unfold P evaluate
    rw [MvPolynomial.eval₂_sum, ← sum_attach (indices R.length D)]
    apply sum_congr rfl
    intro a _
    rw [MvPolynomial.eval₂_monomial, idx_prod, mul_comm]
    rfl

theorem representsAt {R : List ℚ} {s : ℚ} (hd : 0 < D) (hq : QuotientAt R s D) :
    DotLean.SlopeA.RepresentsAt R.get s D := by
  obtain ⟨x,y,hx,hy,hne,rfl⟩ := hq
  obtain ⟨P,hp,rfl⟩ := poly_of_rep hx
  obtain ⟨Q,hq,rfl⟩ := poly_of_rep hy
  exact ⟨hd,P,Q,hp,hq,hne,rfl⟩

/-- Extract coefficients of any bounded polynomial on Li's simplex. -/
theorem rep_of_poly {R : List ℚ} {P : MvPolynomial (Fin R.length) ℤ}
    (h : DotLean.SlopeA.boundedPoly P D) :
    Represents R D D (P.eval₂ (Int.castRingHom ℚ) R.get) := by
  let I := indices R.length D
  let c (a : List ℕ) := if ha : a ∈ I then P.coeff (idx ⟨a,ha⟩) else 0
  have hsub : P.support ⊆ I.attach.image idx := by
    intro e he
    have hsum : e.sum (fun _ b => b) ≤ D :=
      (Finset.le_sup (f := fun s : Fin R.length →₀ ℕ => s.sum (fun _ b => b)) he).trans h.1
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Fin.sum_ofFn] at hsum
    let a : ↥I := ⟨List.ofFn e,mem_indices.mpr ⟨List.length_ofFn,hsum⟩⟩
    refine mem_image.mpr ⟨a,mem_attach ..,?_⟩
    exact DFunLike.coe_injective (List.ofFn_injective (ofFn_idx a))
  refine ⟨c,?_,?_⟩
  · intro a ha
    simp only [c,dif_pos (show a ∈ I from ha)]
    let e := idx (k := R.length) (D := D) ⟨a,ha⟩
    change |P.coeff e| ≤ _
    by_cases he : e ∈ P.support
    · rw [← Int.natCast_natAbs]
      exact_mod_cast h.2 e he
    · rw [MvPolynomial.notMem_support_iff.mp he, abs_zero]
      positivity
  · unfold evaluate
    rw [← sum_attach, MvPolynomial.eval₂_eq, sum_subset hsub, sum_image idx_injective.injOn]
    · apply sum_congr rfl
      intro a _
      simp only [c,dif_pos (show a.val ∈ I from a.property)]
      rw [← idx_prod R a,mul_comm]
      rfl
    · intro e _ he
      rw [MvPolynomial.notMem_support_iff.mp he, map_zero, zero_mul]

theorem representsAt_iff {R : List ℚ} {s : ℚ} :
    DotLean.SlopeA.RepresentsAt R.get s D ↔ 0 < D ∧ QuotientAt R s D := by
  constructor
  · rintro ⟨hd,P,Q,hp,hq,hne,he⟩
    exact ⟨hd,_,_,rep_of_poly hp,rep_of_poly hq,hne,he⟩
  · exact fun h => representsAt h.1 h.2


lemma cast_maximum (R : List ℚ) (A : Slopes.Points) :
    (dirs R).sup' (has_dirs R) (fun r => ((A.image (π r)).card : ℝ)) = (maximum R A : ℝ) := by
  unfold maximum
  apply le_antisymm
  · exact sup'_le _ _ fun r hr => Nat.cast_le.mpr (le_sup' (fun r => (A.image (π r)).card) hr)
  · obtain ⟨r,hr,he⟩ := exists_mem_eq_sup' (has_dirs R) (fun r => (A.image (π r)).card)
    rw [he]
    exact le_sup' (fun r => ((A.image (π r)).card : ℝ)) hr

theorem card_exponents (R : List ℚ) (s : ℚ) :
    SlopesFinite.CardExponents (dirs R) (has_dirs R) s =
    {σ : ℝ | ∀ A : Slopes.Points, A.Nonempty →
      ((A.image (π (some s))).card : ℝ) ≤ (maximum R A : ℝ)^σ} := by
  have hproj : SlopesFinite.proj (F := ℚ) = π := by
    funext r z
    cases r <;> rfl
  unfold SlopesFinite.CardExponents SlopesFinite.CardBound
  simp only [hproj, ← cast_maximum]
  congr!

end Bridge

/-- Pointwise deficit for the actual rational projection exponent, for every witness. -/
theorem strong_gap {R : List ℚ} {s : ℚ} {D : ℕ} (hd : 0 < D) (hq : QuotientAt R s D) :
    1/(5+150*((R.length:ℝ)+1)*D) ≤ 2 - Slopes.Total.SD R s := by
  have h := (DotLean.SlopeA.A_left_of_rep (dirs R) (has_dirs R) R.get
    ((mem_dirs R 0).mpr (Or.inl rfl)) ((mem_dirs R 1).mpr (Or.inr (Or.inl rfl)))
    (mem_insert_self ..) (fun i => (mem_dirs R _).mpr (Or.inr (Or.inr (List.get_mem R i))))
    s (Bridge.representsAt hd hq)).2
  rw [Bridge.card_exponents, (least_real R s).1.csInf_eq] at h
  exact h

end Projections
