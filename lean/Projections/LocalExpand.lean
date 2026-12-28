import Projections.LocalBasic

/-! Localization uses one active set of colors, chosen by a finite maximum.
Growing a set A to the high-degree neighbors in all three colors preserves
many marks. The new set still has a small sumset with A. -/

namespace Projections.Local
open Finset
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Every subset of the active colors meets many marks. -/
theorem active {E : Finset (G × G)} {n : ℝ} (hn : 0 < n) (he : sz (colors E) ≤ n) :
    ∃ U ⊆ colors E, sz E ≤ 2 * sz (inside E U) ∧
      ∀ A ⊆ U, sz E * sz A ≤ 2*n * (sz (inside E U) - sz (inside E (U \ A))) := by
  let score := fun U => 2*n*sz (inside E U) - sz E * sz U
  obtain ⟨U,hu,hh⟩ := (colors E).powerset.exists_max_image score (powerset_nonempty _)
  have hU := mem_powerset.mp hu
  refine ⟨U,hU,?_,?_⟩
  · have h := hh (colors E) (mem_powerset.mpr (Subset.refl _))
    unfold score at h
    rw [inside_self] at h
    apply le_of_mul_le_mul_left _ hn
    linarith only [h, mul_le_mul_of_nonneg_left he (sz_nonneg E),
      mul_nonneg (sz_nonneg E) (sz_nonneg U)]
  intro A ha
  have h := hh (U \ A) (mem_powerset.mpr (sdiff_subset.trans hU))
  unfold score at h
  rw [sz_sdiff ha] at h
  linarith only [h]

private def good (U A : Finset G) (b : G) : Finset G :=
  A.filter fun x => -(b+x) ∈ U

private def step (U A : Finset G) (q : ℝ) : Finset G :=
  A ∪ U.filter fun b => q ≤ sz (good U A b)

private def rarePairs (U A : Finset G) (q : ℝ) : Finset (G × G) :=
  ((U \ step U A q) ×ˢ A).filter fun e => -(e.1+e.2) ∈ U

private theorem rare_size (U A : Finset G) {q : ℝ} (hq : 0 ≤ q) :
    sz (rarePairs U A q) ≤ sz U * q := by
  let B := U \ step U A q
  have sub : ∀ e ∈ rarePairs U A q, e.1 ∈ B :=
    fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  rw [sz_fiber Prod.fst sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sz_mono (show B ⊆ U from sdiff_subset)) hq)
  rw [← sum_const_sz]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨hu, hout⟩ := mem_sdiff.mp hb
  have hs : sz (good U A b) < q := lt_of_not_ge fun h =>
    hout (mem_union_right _ (mem_filter.mpr ⟨hu,h⟩))
  refine le_trans ?_ hs.le
  refine sz_inj Prod.snd ?_ ?_
  · intro e he
    obtain ⟨hr,hb⟩ := mem_filter.mp he
    obtain ⟨hp,hz⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨(mem_product.mp hp).2,by rw [← hb]; exact hz⟩
  exact fun _ hp _ ht he => Prod.ext
      ((mem_filter.mp hp).2.trans (mem_filter.mp ht).2.symm) he

private def reorder (p : G × G) : Finset (G × G) :=
  let z := -(p.1 + p.2)
  {(p.1,p.2), (p.2,p.1), (p.1,z), (z,p.1), (p.2,z), (z,p.2)}

private lemma reorder_size (R : Finset (G × G)) :
    sz (R.biUnion reorder) ≤ 6 * sz R := by
  have six (p : G × G) : (reorder p).card ≤ 6 := by
    unfold reorder
    simp only
    iterate 5 apply (card_insert_le _ _).trans; apply Nat.succ_le_succ
    exact (card_singleton _).le
  have h := (card_biUnion_le (s := R) (t := reorder)).trans
    (sum_le_sum (fun p _ => six p))
  rw [sum_const, smul_eq_mul, mul_comm] at h
  unfold sz
  exact_mod_cast h

private lemma cover (E : Finset (G × G)) (U A : Finset G) (q : ℝ) :
    inside E U ⊆ (inside E (U \ A) ∪ inside E (step U A q)) ∪
      (rarePairs U A q).biUnion reorder := by
  rintro ⟨x,y⟩ h
  obtain ⟨he,hx,hy,hz⟩ := mem_filter.mp h
  let z := -(x+y)
  change z ∈ U at hz
  change x ∈ U at hx
  change y ∈ U at hy
  let S := step U A q
  by_cases hi : (x,y) ∈ inside E (U \ A)
  · exact mem_union_left _ (mem_union_left _ hi)
  by_cases ho : (x,y) ∈ inside E S
  · exact mem_union_left _ (mem_union_right _ ho)
  apply mem_union_right
  have meet : x ∈ A ∨ y ∈ A ∨ z ∈ A := by
    by_contra! hn
    exact hi <| mem_filter.mpr ⟨he,mem_sdiff.mpr ⟨hx,hn.1⟩,
      mem_sdiff.mpr ⟨hy,hn.2.1⟩,mem_sdiff.mpr ⟨hz,hn.2.2⟩⟩
  have miss : x ∉ S ∨ y ∉ S ∨ z ∉ S := by
    by_contra! hn
    exact ho <| mem_filter.mpr ⟨he,hn⟩
  have lift (b a : G) (hb : b ∈ U) (ha : a ∈ A) (hb' : b ∉ S)
      (hs : -(b+a) ∈ U) (hm : (x,y) ∈ reorder (b,a)) :
      (x,y) ∈ (rarePairs U A q).biUnion reorder :=
    mem_biUnion.mpr ⟨(b,a),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hb,hb'⟩,ha⟩,hs⟩,hm⟩
  have hyx : -(y+x) = z := by unfold z; abel
  have hxz : -(x+z) = y := by unfold z; abel
  have hzx : -(z+x) = y := by unfold z; abel
  have hyz : -(y+z) = x := by unfold z; abel
  have hzy : -(z+y) = x := by unfold z; abel
  rcases meet with ha | ha | ha <;> rcases miss with hb | hb | hb
  · exact False.elim (hb (mem_union_left _ ha))
  · exact lift y x hy ha hb (hyx.symm ▸ hz) (by simp [reorder])
  · exact lift z x hz ha hb (by rw [hzx]; exact hy) (by simp [reorder,hzx])
  · exact lift x y hx ha hb hz (by simp [reorder])
  · exact False.elim (hb (mem_union_left _ ha))
  · exact lift z y hz ha hb (by rw [hzy]; exact hx) (by simp [reorder,hzy])
  · exact lift x z hx ha hb (by rw [hxz]; exact hy) (by simp [reorder,hxz])
  · exact lift y z hy ha hb (by rw [hyz]; exact hx) (by simp [reorder,hyz])
  · exact False.elim (hb (mem_union_left _ ha))

private lemma step_mass {E : Finset (G × G)} {A U : Finset G} {n p : ℝ}
    (hn : 0 < n) (hu : sz U ≤ n) (hp : 0 < p) (hm : 2*p*n^2 ≤ sz E)
    (hact : sz E * sz A ≤ 2*n * (sz (inside E U) - sz (inside E (U \ A)))) :
    sz E * sz A ≤ 4*n*sz (inside E (step U A (p*sz A/12))) := by
  let q := p*sz A/12
  have hq : 0 ≤ q := by unfold q; have := sz_nonneg A; positivity
  have h1 := (sz_mono (cover E U A q)).trans <| (sz_union _ _).trans
    (add_le_add (sz_union _ _) (reorder_size _))
  have h2 := (rare_size U A hq).trans (mul_le_mul_of_nonneg_right hu hq)
  have h3 := mul_le_mul_of_nonneg_left h1 hn.le
  have h4 := mul_le_mul_of_nonneg_left h2 hn.le
  have h5 := mul_le_mul_of_nonneg_right hm (sz_nonneg A)
  unfold q at h3 h4
  linarith only [hact,h3,h4,h5]

private lemma step_cost {A U : Finset G} {q : ℝ} (hq : q ≤ sz A) :
    sz (step U A q + A) * q ≤ (sz U + sz (A + A)) * sz (A - A) := by
  let W := -U ∪ (A + A)
  have hw : sz W ≤ sz U + sz (A + A) := by
    simpa only [W,sz,card_neg] using sz_union (-U) (A+A)
  have deg (b : G) (hb : b ∈ step U A q) :
      q ≤ sz (A.filter fun x => b+x ∈ W) := by
    rcases mem_union.mp hb with ha | hu
    · exact hq.trans (sz_mono (fun x hx => mem_filter.mpr ⟨hx,
        mem_union_right _ (mem_add.mpr ⟨b,ha,x,hx,rfl⟩)⟩))
    · refine (mem_filter.mp hu).2.trans (sz_mono ?_)
      intro x hx
      have hz := mem_filter.mp hx
      exact mem_filter.mpr ⟨hz.1,mem_union_left _ (mem_neg.mpr ⟨_,hz.2,neg_neg _⟩)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (sz_nonneg _))
  refine popular _ _ _ (fun c u => c-u) (fun _ => sub_left_injective) ?_
  intro c hc
  obtain ⟨b,hb,a,ha,rfl⟩ := mem_add.mp hc
  refine (deg b hb).trans (sz_inj (fun x => b+x) ?_ (fun _ _ _ _ he => add_left_cancel he))
  intro x hx
  obtain ⟨hx,hw⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hw,?_⟩
  rw [show b+a-(b+x)=a-x by abel]
  exact mem_sub.mpr ⟨a,ha,x,hx,rfl⟩

theorem expand {E : Finset (G × G)} {A U : Finset G} {n p : ℝ}
    (hn : 0 < n) (hu : sz U ≤ n) (hp : 0 < p) (hp' : p ≤ 1) (hm : 2*p*n^2 ≤ sz E)
    (ha : A ⊆ U)
    (hact : sz E * sz A ≤ 2*n * (sz (inside E U) - sz (inside E (U \ A)))) :
    ∃ S, A ⊆ S ∧ S ⊆ U ∧ sz E * sz A ≤ 4*n*sz (inside E S) ∧
      sz (S + A) * (p*sz A/12) ≤ (n + sz (A+A)) * sz (A-A) := by
  refine ⟨step U A (p*sz A/12),subset_union_left,union_subset ha (filter_subset _ _),
    step_mass hn hu hp hm hact,?_⟩
  have hq : p*sz A/12 ≤ sz A := by
    linarith only [mul_le_mul_of_nonneg_right hp' (sz_nonneg A), sz_nonneg A]
  exact (step_cost hq).trans (mul_le_mul_of_nonneg_right
    (add_le_add_left hu _) (sz_nonneg _))

end
end Projections.Local
