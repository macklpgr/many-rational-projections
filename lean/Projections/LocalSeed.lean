import Projections.LocalBasic

/-! A dense set of marks with few colors contains a large set of first
coordinates with small difference set. All cardinal losses are explicit. -/

namespace Projections.Local
open Finset
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def nb (E : Finset (G × G)) (U : Finset G) (y : G) : Finset G :=
  U.filter fun x => (x,y) ∈ E

private lemma nb_mass {E : Finset (G × G)} {U : Finset G} (h : colors E ⊆ U) :
    sz E ≤ ∑ y ∈ U, sz (nb E U y) := by
  rw [sz_fiber Prod.snd (fun p hp => (colors_sub.mp h p hp).2.1)]
  refine sum_le_sum fun y _ => sz_inj Prod.fst ?_ ?_
  · rintro ⟨x,z⟩ hp
    obtain ⟨hm,rfl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(colors_sub.mp h _ hm).1,hm⟩
  · exact fun _ hp _ hq he => Prod.ext he
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

private def diffs (U : Finset G) (t : ℝ) : Finset G :=
  (U - U).filter fun d => t ≤ sz (U.filter fun x => d+x ∈ U)

private lemma diffs_size (U : Finset G) (t : ℝ) : sz (diffs U t) * t ≤ sz U * sz U :=
  popular _ U U (· + ·) (fun _ => fun _ _ h => add_right_cancel h)
    (fun _ hd => (mem_filter.mp hd).2)

private lemma rare {E : Finset (G × G)} {U : Finset G} (h : colors E ⊆ U)
    (t : ℝ) {x z : G} (hx : x ∈ U) (hz : z ∈ U) (hr : x-z ∉ diffs U t) :
    sz (U.filter fun y => (x,y) ∈ E ∧ (z,y) ∈ E) ≤ t := by
  have ht : sz (U.filter fun u => x-z+u ∈ U) < t :=
    lt_of_not_ge fun hm => hr (mem_filter.mpr
      ⟨mem_sub.mpr ⟨x,hx,z,hz,rfl⟩,hm⟩)
  refine le_trans ?_ ht.le
  refine sz_inj (fun y => -(x+y)) ?_ ?_
  · intro y hy
    obtain ⟨_,hxy,hzy⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨(colors_sub.mp h _ hxy).2.2,?_⟩
    rw [show x-z+ -(x+y) = -(z+y) by abel]
    exact (colors_sub.mp h _ hzy).2.2
  · intro y _ y' _ he
    exact add_left_cancel (neg_injective he)

private def bad (P D : Finset G) (x : G) : Finset G :=
  D.filter fun z => x-z ∉ P

private def countBad (P D : Finset G) : ℝ := ∑ x ∈ D, sz (bad P D x)

private lemma bad_bound {E : Finset (G × G)} {U : Finset G} (h : colors E ⊆ U)
    {t : ℝ} (ht : 0 < t) :
    (∑ y ∈ U, countBad (diffs U t) (nb E U y)) ≤ sz U * (sz U * t) := by
  let P := diffs U t
  have expand (y : G) : countBad P (nb E U y) =
      ∑ x ∈ U, ∑ z ∈ U, if x-z ∉ P ∧ (x,y) ∈ E ∧ (z,y) ∈ E then (1:ℝ) else 0 := by
    simp only [countBad, bad, nb, sz_filter, filter_filter, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : (x,y) ∈ E
    · simp [hx, and_comm]
    · simp [hx]
  change (∑ y ∈ U, countBad P (nb E U y)) ≤ _
  simp_rw [expand]
  rw [sum_comm, ← sum_const_sz]
  refine sum_le_sum fun x hx => ?_
  rw [sum_comm, ← sum_const_sz]
  refine sum_le_sum fun z hz => ?_
  by_cases hr : x-z ∈ P
  · simpa [hr] using ht.le
  · simp only [hr, not_false_eq_true, true_and, sum_boole]
    exact rare h t hx hz hr

private lemma large_nb {E : Finset (G × G)} {U : Finset G} (h : colors E ⊆ U)
    {n p : ℝ} (hn : 0 < n) (hu : sz U ≤ n) (hp : 0 < p) (hp' : p ≤ 1)
    (hm : p*n^2 ≤ sz E) :
    ∃ D ⊆ U, p*n/2 ≤ sz D ∧
      16 * countBad (diffs U (p^3*n/128)) D ≤ p*n*sz D := by
  let t := p^3*n/128
  have ht : 0 < t := by unfold t; positivity
  have hb := (bad_bound h ht).trans (show sz U * (sz U * t) ≤ n * (n * t) by
    have := sz_nonneg U
    gcongr)
  have hma := mul_le_mul_of_nonneg_left (hm.trans (nb_mass h)) (show 0 ≤ p*n by positivity)
  have hu' := mul_le_mul_of_nonneg_right hu (show 0 ≤ p^2*n^2/2 by positivity)
  have hp3 := mul_le_mul_of_nonneg_left hp' (show 0 ≤ p^2 * n^3 by positivity)
  have htot : (∑ _y ∈ U, p^2*n^2/2) <
      ∑ y ∈ U, (p*n*sz (nb E U y) - 16 * countBad (diffs U t) (nb E U y)) := by
    rw [sum_const_sz, sum_sub_distrib, ← mul_sum, ← mul_sum]
    unfold t at *
    linarith only [hb, hma, hu', hp3, show 0 < p^2*n^3 by positivity]
  obtain ⟨y,_,hy⟩ := exists_lt_of_sum_lt htot
  refine ⟨nb E U y,filter_subset _ _,?_,?_⟩
  · have h0 : 0 ≤ countBad (diffs U t) (nb E U y) :=
      sum_nonneg fun _ _ => sz_nonneg _
    apply le_of_mul_le_mul_left _ (show 0 < p*n by positivity)
    linarith only [h0,hy]
  · change 16 * countBad (diffs U t) _ ≤ _
    linarith only [hy, show 0 < p^2*n^2 by positivity]

private lemma prune (P D : Finset G) {r : ℝ} (hr : 0 < r) (hd : r/2 ≤ sz D)
    (hb : 16 * countBad P D ≤ r*sz D) :
    ∃ A ⊆ D, r/4 ≤ sz A ∧ sz (A - A) * (r/4) ≤ sz P * sz P := by
  let R := D.filter fun x => r/8 < sz (bad P D x)
  let A := D \ R
  have hrs : R ⊆ D := filter_subset _ _
  have hra : sz R * (r/8) ≤ countBad P D := by
    rw [← sum_const_sz]
    exact (sum_le_sum (s := R) (f := fun _ => r/8) (g := fun x => sz (bad P D x))
      fun _ hx => (mem_filter.mp hx).2.le).trans
      (sum_le_sum_of_subset_of_nonneg hrs <| fun _ _ _ => sz_nonneg _)
  have hcut : sz R ≤ sz D/2 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hb,hra]
  have small (x : G) (hx : x ∈ A) : sz (bad P D x) ≤ r/8 := by
    obtain ⟨hx,hnot⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun hu => hnot (mem_filter.mpr ⟨hx,hu⟩)
  refine ⟨A, sdiff_subset, ?_, ?_⟩
  · change r/4 ≤ sz (D \ R)
    rw [sz_sdiff hrs]
    linarith only [hd,hcut]
  refine popular _ _ _ (fun c u => u-c) (fun _ _ _ he => sub_right_injective he) ?_
  intro c hc
  obtain ⟨x,hx,w,hw,rfl⟩ := mem_sub.mp hc
  let B := bad P D x ∪ bad P D w
  have hB : B ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have hgood : r/4 ≤ sz (D \ B) := by
    rw [sz_sdiff hB]
    have hsum : sz B ≤ _ := sz_union (bad P D x) (bad P D w)
    linarith only [hd, hsum, small x hx, small w hw]
  refine hgood.trans (sz_inj (fun z => x-z) ?_ (fun _ _ _ _ he => sub_right_injective he))
  intro z hz
  obtain ⟨hz, hz'⟩ := mem_sdiff.mp hz
  refine mem_filter.mpr ⟨?_,?_⟩
  · exact by_contra fun ht => hz' (mem_union_left _ (mem_filter.mpr ⟨hz,ht⟩))
  · rw [show x-z-(x-w) = w-z by abel]
    exact by_contra fun ht => hz' (mem_union_right _ (mem_filter.mpr ⟨hz,ht⟩))

theorem seed {E : Finset (G × G)} {U : Finset G} (h : colors E ⊆ U)
    {n p : ℝ} (hn : 0 < n) (hu : sz U ≤ n) (hp : 0 < p) (hp' : p ≤ 1)
    (hm : p*n^2 ≤ sz E) :
    ∃ A ⊆ U, p*n/4 ≤ sz A ∧ p^7 * sz (A - A) ≤ 65536 * n := by
  obtain ⟨D,hD,hd,hb⟩ := large_nb h hn hu hp hp' hm
  let P := diffs U (p^3*n/128)
  obtain ⟨A,ha,hsize,hsub⟩ := prune P D (mul_pos hp hn) hd hb
  refine ⟨A,ha.trans hD,hsize,?_⟩
  have hP : p^3*sz P ≤ 128*n := by
    have hu2 := mul_self_le_mul_self (sz_nonneg U) hu
    have hdif : sz P * (p^3*n/128) ≤ n*n :=
      (diffs_size U _).trans hu2
    apply le_of_mul_le_mul_right _ hn
    linarith only [hdif]
  have hP2 := mul_self_le_mul_self (mul_nonneg (pow_nonneg hp.le 3) (sz_nonneg P)) hP
  have hb' := mul_le_mul_of_nonneg_left hsub (show 0 ≤ p^6 by positivity)
  apply le_of_mul_le_mul_right _ hn
  linarith only [hb',hP2]

end
end Projections.Local
