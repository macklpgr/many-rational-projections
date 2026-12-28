import Projections.WordLaw
import Monomials

/-! Expand Li's bounded evaluations into signed lists of products.
Pad with the unit slope before partitioning into blocks. -/

namespace Projections.Many
open Slopes.Projections Finset
noncomputable section

private lemma geom (k d : ℕ) : ∑ i ∈ range (d+1), k^(d-i) ≤ (k+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    have h := Nat.mul_le_mul_right k (Nat.pow_le_pow_left (Nat.le_succ k) d)
    rw [pow_succ,pow_succ (k+1)]
    exact (add_le_add ih h).trans_eq (by rw [Nat.succ_eq_add_one]; ring)

private lemma count (k d : ℕ) : (indices k d).card ≤ (k+1)^d := by
  induction k generalizing d with
  | zero => simp [indices]
  | succ k ih =>
    rw [indices]
    exact card_biUnion_le.trans
      ((sum_le_sum (fun i _ => card_image_le.trans (ih (d-i)))).trans (geom (k+1) d))

private lemma spell (R T : List ℚ) (a : List ℕ)
    (hsub : ∀ r ∈ T, r ∈ R) (hlen : a.length = T.length) :
    ∃ w : List (Fin (R.length+1)), w.length = a.sum ∧
      (w.map (letters R)).prod = monoValue T a := by
  induction T generalizing a with
  | nil =>
    have : a = [] := by simpa using hlen
    subst a
    exact ⟨[],rfl,rfl⟩
  | cons r T ih =>
    cases a with
    | nil => simp at hlen
    | cons b a =>
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp (hsub _ List.mem_cons_self)
      obtain ⟨w,hl,he⟩ := ih a (fun s hs => hsub s (List.mem_cons_of_mem _ hs))
        (by simpa using hlen)
      refine ⟨List.replicate b i.succ ++ w,by simp [hl],?_⟩
      rw [List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,he,
        show letters R i.succ = r from hi]
      rfl

private lemma blocks {R : List ℚ} {D v m : ℕ} (hvm : D ≤ v*m)
    (a : ↥(indices R.length D)) :
    ∃ b : Fin v → Fin m → Fin (R.length+1),
      (∏ j, word (letters R) (b j)) = monoValue R a.val := by
  obtain ⟨hl,hs⟩ := mem_indices.mp a.property
  obtain ⟨w,hw,he⟩ := spell R R a.val (fun _ h => h) hl
  let u := w ++ List.replicate (v*m-w.length) 0
  have hu : u.length = v*m := by
    simp only [u,List.length_append,List.length_replicate]
    exact Nat.add_sub_of_le (hw.trans_le (hs.trans hvm))
  have hup : (u.map (letters R)).prod = monoValue R a.val := by
    simp only [u,List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,he]
    rw [show letters R 0 = 1 from rfl,one_pow,mul_one]
  let e : Fin v × Fin m ≃ Fin u.length := finProdFinEquiv.trans (finCongr hu.symm)
  refine ⟨fun i j => u.get (e (i,j)),?_⟩
  have h := e.prod_comp (letters R ∘ u.get)
  rw [Fintype.prod_prod_type,← Fin.prod_ofFn (letters R ∘ u.get),← List.map_ofFn,
    List.ofFn_get,hup] at h
  exact h

private def digit (z : ℤ) (j : ℕ) : ℚ := if j < z.natAbs then z.sign else 0

private lemma digit_ok (z : ℤ) (j : ℕ) :
    digit z j = 0 ∨ digit z j = 1 ∨ digit z j = -1 := by
  unfold digit
  split
  · rcases Int.sign_trichotomy z with h|h|h <;> simp [h]
  · exact Or.inl rfl

private lemma digit_sum {z : ℤ} {D : ℕ} (h : |z| ≤ 2^D) :
    (∑ j : Fin (2^D), digit z j.val) = (z:ℚ) := by
  have hz : z.natAbs ≤ 2^D := by
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  rw [Fin.sum_univ_eq_sum_range (digit z),← sum_subset (range_mono hz)]
  · refine (sum_congr rfl (fun j hj => if_pos (mem_range.mp hj) :
      ∀ j ∈ range z.natAbs, digit z j = (z.sign : ℚ))).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
    rw [← Int.cast_natCast (R:=ℚ),← Int.cast_mul,Int.sign_mul_natAbs]
  · intro j _ hj
    exact if_neg (mt mem_range.mpr hj)

/-- The number of terms counts formal monomials before evaluation.
Repeated values or a zero evaluation need no special treatment. -/
theorem expand_padded {R : List ℚ} {x : ℚ} {D v m : ℕ}
    (hvm : D ≤ v*m)
    (hx : Slopes.Eval R D D x) :
    ∃ (a : Fin ((2*(R.length+1))^D) → Fin v → Fin m → Fin (R.length+1))
      (s : Fin ((2*(R.length+1))^D) → ℚ),
      (∀ i, s i = 0 ∨ s i = 1 ∨ s i = -1) ∧
      x = (∑ i, s i * ∏ j, word (letters R) (a i j)) := by
  obtain ⟨c,hc,rfl⟩ := eval_iff.mp hx
  let I := ↥(indices R.length D)
  let A := I × Fin (2^D)
  let B := Fin ((2*(R.length+1))^D)
  have hcard : Fintype.card A ≤ Fintype.card B := by
    unfold A I B
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_fin,
      mul_pow,mul_comm (2^D)]
    exact Nat.mul_le_mul_right _ (count R.length D)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  choose b hb using blocks (R:=R) hvm
  let a := Function.extend e (fun j : A => b j.1) (fun _ : B => fun _ _ => 0)
  let s₀ := fun j : A => digit (c j.1.val) j.2.val
  let s := Function.extend e s₀ (fun _ : B => (0:ℚ))
  refine ⟨a,s,?_,?_⟩
  · intro i
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      rw [show s (e j) = s₀ j from e.injective.extend_apply _ _ _]
      exact digit_ok _ _
    · exact Or.inl (Function.extend_apply' _ _ _ h)
  let f (j : A) := s₀ j * monoValue R j.1.val
  have h : evaluate R D c = ∑ j : A, f j := by
    unfold evaluate A
    rw [← sum_attach,Fintype.sum_prod_type]
    refine sum_congr rfl ?_
    intro j _
    dsimp only [f,s₀]
    rw [← sum_mul,digit_sum (hc _ j.property),mul_comm]
  refine h.trans (Fintype.sum_of_injective e e.injective f _ ?_ ?_)
  · intro i hi
    rw [show s i = 0 from Function.extend_apply' _ _ _ hi,zero_mul]
  · intro j
    rw [show s (e j) = s₀ j from e.injective.extend_apply _ _ _,
      show a (e j) = b j.1 from e.injective.extend_apply _ _ _,hb]

theorem expand_words {R : List ℚ} {x : ℚ} {D v m : ℕ}
    (_hd : 0 < D) (_hv : 0 < v) (_hm : 0 < m) (hvm : D ≤ v*m)
    (hx : Slopes.Eval R D D x) :
    ∃ (a : Fin ((2*(R.length+1))^D) → Fin v → Fin m → Fin (R.length+1))
      (s : Fin ((2*(R.length+1))^D) → ℚ),
      (∀ i, s i = 0 ∨ s i = 1 ∨ s i = -1) ∧
      x = (∑ i, s i * ∏ j, word (letters R) (a i j)) := by
  exact expand_padded hvm hx

end
end Projections.Many
