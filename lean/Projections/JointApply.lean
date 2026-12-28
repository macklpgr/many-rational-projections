/- Certificates for polynomial pairs, with an optional shorter row for
   constants. The occurrence index records which input is used. -/
import Projections.JointTokens

namespace Projections.Joint
open SlopesFinite SlopesFinite.State SlopesFinite.Polynomial ReuseEntropy
  ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section
variable {G : Type} [AddCommGroup G] {k m d J a b : ℕ}
attribute [local instance] State.finite

def width (a b e : ℕ) := if e = 0 then a else b
def size (k d : ℕ) := 2*2^d*(k+1)^d
def load (k d a b : ℕ) : ℝ :=
  (size k d:ℝ)*(1/b) + ((2*2^d:ℕ):ℝ)*(1/a-1/b)

theorem card_terms (P Q : Poly k) (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (cp : ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2^d)
    (cq : ∀ e ∈ Q.support, (MvPolynomial.coeff e Q).natAbs ≤ 2^d) :
    Fintype.card (Terms P Q) ≤ size k d := by
  rw [Fintype.card_sum]
  exact (Nat.add_le_add (token_card P dp cp) (token_card Q dq cq)).trans_eq
    (by unfold size; ring)

theorem load_bound (P Q : Poly k) (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (cp : ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2^d)
    (cq : ∀ e ∈ Q.support, (MvPolynomial.coeff e Q).natAbs ≤ 2^d)
    (ha : 0 < a) (hab : a ≤ b) :
    (∑ i : Terms P Q, (1:ℝ)/arity P Q (width a b) i) ≤ load k d a b := by
  classical
  let U := Finset.univ.filter (fun i : Terms P Q => (code P Q i).1.length = 0)
  have hU : U.card ≤ 2*2^d := by
    obtain ⟨tag,ht⟩ := tag_exists P Q cp cq
    have he (i : U) : (code P Q i.1).1 = [] :=
      List.length_eq_zero_iff.mp (Finset.mem_filter.mp i.2).2
    have hi : Function.Injective (fun i : U => tag i.1) := by
      intro i j h
      exact Subtype.ext (ht _ _ ((he i).trans (he j).symm) h)
    simpa [Index] using Fintype.card_le_of_injective _ hi
  have hu : (U.card:ℝ) ≤ ((2*2^d:ℕ):ℝ) := by exact_mod_cast hU
  have hn : (Fintype.card (Terms P Q):ℝ) ≤ size k d :=
    by exact_mod_cast card_terms P Q dp dq cp cq
  have ht (i : Terms P Q) : (1:ℝ)/arity P Q (width a b) i =
      1/b + (if (code P Q i).1.length = 0 then (1:ℝ)/a-1/b else 0) := by
    unfold arity width
    split <;> ring
  simp_rw [ht]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul,Finset.card_univ]
  exact add_le_add (mul_le_mul_of_nonneg_right hn (by positivity))
    (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hab))))

structure Parameters (k d : ℕ) where
  m : ℕ
  J : ℕ
  a : ℕ
  b : ℕ
  M : ℝ
  g : ℝ
  ha : 0 < a
  hab : a ≤ b
  hM : 0 < M
  scalar : (1+g)*((1+1/M)^J-1) ≤ 1
  fee : load k d a b ≤ g
  ids : b+1 ≤ count m J 0 false
  rows : ∀ e ≤ d, ∀ s, 2*2^d*width a b e ≤ count m J e s
  cost : M*((m:ℝ)+k) ≤ 8*((k:ℝ)+1)*d

def pairGain (Z : State G) (r : Fin k → G →+ G) (P Q : Poly k) :=
  entropy (prod Z.law Z.law)
    ((fun w : G × G => polynomialMap r Q w.1 - polynomialMap r P w.2) ∘
      split Z.value Z.value) - Z.H0

set_option maxHeartbeats 1000000 in
theorem pair_bound (Z : State G) (r : Fin k → G →+ G) (P Q : Poly k)
    (hc : ∀ i j x, r i (r j x) = r j (r i x))
    (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (cp : ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2^d)
    (cq : ∀ e ∈ Q.support, (MvPolynomial.coeff e Q).natAbs ≤ 2^d)
    (t : Parameters k d) :
    pairGain Z r P Q ≤ t.M * budget t.m Z r := by
  classical
  let n := width t.a t.b
  have hn (i : Terms P Q) : 0 < arity P Q n i := by
    unfold arity n width
    split
    · exact t.ha
    · exact t.ha.trans_le t.hab
  have hid (i : Terms P Q) : ∃ e : Fin (arity P Q n i + 1) ↪ Word (Letters k t.m) t.J,
      ∀ j, wordMap (action t.m r) t.J (e j) = AddMonoidHom.id G := by
    have hb : arity P Q n i ≤ t.b := by
      unfold arity n width
      split
      · exact t.hab
      · exact le_rfl
    have hh : Fintype.card (Fin (arity P Q n i + 1)) ≤ count t.m t.J 0 false := by
      rw [Fintype.card_fin]
      exact (Nat.add_le_add_right hb 1).trans t.ids
    obtain ⟨e,he⟩ := slots (([],false) : Code k) hh
    exact ⟨e,fun j => (decode_spec r (e j)).trans (congrArg (evaluate r) (he j))⟩
  choose ids hid using hid
  obtain ⟨row,hr⟩ := row_slots P Q r dp dq cp cq n t.rows
  have hw := (load_bound P Q dp dq cp cq t.ha t.hab).trans t.fee
  have main := certificate Z (action t.m r) none rfl (action_comm t.m r hc) t.J
    (arity P Q n) hn (fun i => evaluate r (code P Q i)) (input P Q)
    (fun w => polynomialMap r Q w.1 - polynomialMap r P w.2)
    (code_sum P Q r) row ids hr hid t.hM hw t.scalar
  exact main.trans (mul_le_mul_of_nonneg_left (cost_le t.m Z r) t.hM.le)

end
end Projections.Joint
