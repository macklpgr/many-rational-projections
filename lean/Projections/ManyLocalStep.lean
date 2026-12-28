import Projections.ManyLocalBasic

/-! Simultaneous enlargement along ordered pairs of distinct directions. -/

namespace Projections.ManyLocal
open Finset Real
open Projections.Local (sz sz_pos sz_inj sz_nonneg sz_mono sz_union sz_sdiff sz_fiber sum_const_sz popular)
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [Module ℚ G] [DecidableEq G]
variable {D : Finset (Option ℚ)} {E F : Finset (G × G)} {U A R : Finset G}

abbrev Link := Option ℚ × Option ℚ

def neighbors (E : Finset (G × G)) (A : Finset G) (i : Link) (b : G) :=
  E.filter fun p => proj i.1 p = b ∧ proj i.2 p ∈ A

def high (E : Finset (G × G)) (U A : Finset G) (q : ℝ) (i : Link) :=
  U.filter fun b => q ≤ sz (neighbors E A i b)

def step (D : Finset (Option ℚ)) (E : Finset (G × G)) (U A : Finset G) (q : ℝ) :=
  A ∪ D.offDiag.biUnion (high E U A q)

lemma step_subset (h : A ⊆ U) (D : Finset (Option ℚ)) (E : Finset (G × G)) (q : ℝ) :
    step D E U A q ⊆ U :=
  union_subset h (biUnion_subset_iff_forall_subset.mpr fun _ _ => filter_subset _ _)

private def missed (D : Finset (Option ℚ)) (E : Finset (G × G)) (U A : Finset G)
    (q : ℝ) (i : Link) := E.filter fun p =>
  proj i.1 p ∈ U \ step D E U A q ∧ proj i.2 p ∈ A

private lemma missed_size (i : Link) (hi : i ∈ D.offDiag) {q : ℝ} (hq : 0 ≤ q) :
    sz (missed D E U A q i) ≤ sz U*q := by
  let S := step D E U A q
  have hs : ∀ p ∈ missed D E U A q i, proj i.1 p ∈ U \ S :=
    fun _ h => (mem_filter.mp h).2.1
  rw [sz_fiber (proj i.1) hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (sz_mono (show U \ S ⊆ U from sdiff_subset)) hq)
  rw [← sum_const_sz]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨hu,hout⟩ := mem_sdiff.mp hb
  have hdeg : sz (neighbors E A i b) < q :=
    lt_of_not_ge fun hg => hout (mem_union_right _
      (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hu,hg⟩⟩))
  refine le_trans (sz_mono ?_) hdeg.le
  intro p hp
  obtain ⟨hp,hb⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1,hb,(mem_filter.mp hp).2.2⟩

private lemma cover (D : Finset (Option ℚ)) (E : Finset (G × G)) (U A : Finset G) (q : ℝ) :
    inside D E U ⊆ (inside D E (U \ A) ∪ inside D E (step D E U A q)) ∪
      D.offDiag.biUnion (missed D E U A q) := by
  intro p hp
  obtain ⟨he,hu⟩ := mem_filter.mp hp
  by_cases h : p ∈ inside D E (U \ A)
  · exact mem_union_left _ (mem_union_left _ h)
  by_cases h' : p ∈ inside D E (step D E U A q)
  · exact mem_union_left _ (mem_union_right _ h')
  have meet : ∃ j ∈ D, proj j p ∈ A := by
    by_contra! hn
    exact h (mem_filter.mpr ⟨he,fun i hi => mem_sdiff.mpr ⟨hu i hi,hn i hi⟩⟩)
  have miss : ∃ i ∈ D, proj i p ∉ step D E U A q := by
    by_contra! hn
    exact h' (mem_filter.mpr ⟨he,hn⟩)
  obtain ⟨j,hj,hA⟩ := meet
  obtain ⟨i,hi,hout⟩ := miss
  have hne : i ≠ j := by
    rintro rfl
    exact hout (mem_union_left _ hA)
  exact mem_union_right _ <| mem_biUnion.mpr
    ⟨(i,j),mem_offDiag.mpr ⟨hi,hj,hne⟩,mem_filter.mpr
      ⟨he,mem_sdiff.mpr ⟨hu i hi,hout⟩,hA⟩⟩

/-- A loss of at most one half of the incidence estimate pays for
all the missed pairs of colors. -/
theorem step_mass {n M q : ℝ} (hn : 0 < n) (hu : sz U ≤ n)
    (hm : sz D.offDiag ≤ M) (hq : 0 < q) (hcost : 4*n^2*M*q = sz E * sz A)
    (hact : sz E * sz A ≤ 2*n*(sz (inside D E U) - sz (inside D E (U \ A)))) :
    sz E * sz A ≤ 4*n*sz (inside D E (step D E U A q)) := by
  have h1 := sz_bi D.offDiag (missed D E U A q) (fun i hi => missed_size i hi hq.le)
  have h2 : sz (D.offDiag.biUnion (missed D E U A q)) ≤ M*(n*q) :=
    h1.trans (mul_le_mul hm (mul_le_mul_of_nonneg_right hu hq.le)
      (mul_nonneg (sz_nonneg _) hq.le) ((sz_nonneg _).trans hm))
  have h3 := (sz_mono (cover D E U A q)).trans <| (sz_union _ _).trans
    (add_le_add (sz_union _ _) h2)
  linarith only [hact, hcost, mul_le_mul_of_nonneg_left h3 hn.le]

end
end Projections.ManyLocal
