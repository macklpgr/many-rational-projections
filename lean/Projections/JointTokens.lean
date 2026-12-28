/- Adapted from Astra, sum-difference-rational-complexity, Apache-2.0.
   Modified for this project. One collection of terms for both inputs,
   with a separate tag bound for each unsigned monomial. -/
import Projections.JointWords

namespace Projections.Joint
open SlopesFinite SlopesFinite.State SlopesFinite.Polynomial ReuseEntropy
  ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section
variable {G : Type} [AddCommGroup G] {k m d J : ℕ}
attribute [local instance] State.finite

abbrev Poly (k : ℕ) := MvPolynomial (Fin k) ℤ
abbrev Terms (P Q : Poly k) := Tokens P ⊕ Tokens Q
abbrev Index (d : ℕ) := Bool × Fin (2^d)

def input (P Q : Poly k) : Terms P Q → Bool := Sum.elim (fun _ => true) (fun _ => false)
def symbols (e : Fin k →₀ ℕ) := (Finsupp.toMultiset e).toList
def code (P Q : Poly k) : Terms P Q → Code k
  | .inl i => (symbols i.1.1,negativeSign (MvPolynomial.coeff i.1.1 P))
  | .inr i => (symbols i.1.1,!negativeSign (MvPolynomial.coeff i.1.1 Q))

theorem code_length (P Q : Poly k) (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (i : Terms P Q) : (code P Q i).1.length ≤ d := by
  rcases i with i|i <;> simp only [code,symbols,Multiset.length_toList,Finsupp.card_toMultiset]
  · exact (MvPolynomial.le_totalDegree i.1.2).trans dp
  · exact (MvPolynomial.le_totalDegree i.1.2).trans dq

theorem symbols_inj : Function.Injective (symbols (k:=k)) := by
  intro i j h
  have hm := congrArg (fun xs : List (Fin k) => (xs : Multiset (Fin k))) h
  simp [symbols] at hm
  ext a
  simpa [Finsupp.count_toMultiset] using congrArg (Multiset.count a) hm

theorem tag_exists (P Q : Poly k)
    (cp : ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2^d)
    (cq : ∀ e ∈ Q.support, (MvPolynomial.coeff e Q).natAbs ≤ 2^d) :
    ∃ tag : Terms P Q → Index d,
      ∀ i j, (code P Q i).1 = (code P Q j).1 → tag i = tag j → i = j := by
  let tag : Terms P Q → Index d :=
    Sum.elim (fun i => (true,Fin.castLE (cp _ i.1.2) i.2))
      (fun i => (false,Fin.castLE (cq _ i.1.2) i.2))
  refine ⟨tag,?_⟩
  rintro (⟨i,x⟩|⟨i,x⟩) (⟨j,y⟩|⟨j,y⟩) h ht
  · have he : i = j := Subtype.ext (symbols_inj h)
    subst j
    have he : x = y := Fin.ext (congrArg (fun t : Index d => t.2.val) ht)
    rw [he]
  · simp [tag] at ht
  · simp [tag] at ht
  · have he : i = j := Subtype.ext (symbols_inj h)
    subst j
    have he : x = y := Fin.ext (congrArg (fun t : Index d => t.2.val) ht)
    rw [he]

theorem code_sum (P Q : Poly k) (r : Fin k → G →+ G) (w : G × G) :
    (∑ i, evaluate r (code P Q i) (chooseInput id (input P Q i) w)) =
      polynomialMap r Q w.1 - polynomialMap r P w.2 := by
  have he (i : Tokens Q) : evaluate r (code P Q (.inr i)) = -tokenMap r Q i := by
    unfold evaluate tokenMap code
    cases h : negativeSign (MvPolynomial.coeff i.1.1 Q) <;> simp [h,signed,symbols,monomialMap]
  rw [Fintype.sum_sum_type]
  simp_rw [he]
  change (∑ i : Tokens P, tokenMap r P i w.2) + (∑ i : Tokens Q, (-tokenMap r Q i) w.1) = _
  rw [← AddMonoidHom.finsetSum_apply,← AddMonoidHom.finsetSum_apply,
    Finset.sum_neg_distrib,sum_tokens,sum_tokens,neg_neg,AddMonoidHom.neg_apply]
  exact (add_comm _ _).trans (sub_eq_add_neg _ _).symm

theorem slots (v : Code k) {ι : Type} [Fintype ι]
    (h : Fintype.card ι ≤ count m J v.1.length v.2) :
    ∃ f : ι ↪ Word (Letters k m) J, ∀ i, decode J (f i) = v := by
  have hc : Fintype.card ι ≤ Fintype.card {w : Word (Letters k m) J // decode J w = v} := by
    rw [Fintype.card_subtype,Finset.card_filter]
    exact h.trans_eq (count_eq m J v.1 v.2).symm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨⟨fun i => (e i).1,fun i j h => e.injective (Subtype.ext h)⟩, fun i => (e i).2⟩

def arity (P Q : Poly k) (n : ℕ → ℕ) (i : Terms P Q) := n (code P Q i).1.length

theorem row_slots (P Q : Poly k) (r : Fin k → G →+ G)
    (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (cp : ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2^d)
    (cq : ∀ e ∈ Q.support, (MvPolynomial.coeff e Q).natAbs ≤ 2^d)
    (n : ℕ → ℕ) (h : ∀ e ≤ d, ∀ b, 2*2^d*n e ≤ count m J e b) :
    ∃ row : (Σ i, Fin (arity P Q n i)) ↪ Word (Letters k m) J,
      ∀ ij, wordMap (action m r) J (row ij) = evaluate r (code P Q ij.1) := by
  obtain ⟨tag,ht⟩ := tag_exists P Q cp cq
  have hs (v : Code k) (hv : v.1.length ≤ d) :
      ∃ f : (Index d × Fin (n v.1.length)) ↪ Word (Letters k m) J,
        ∀ i, decode J (f i) = v := by
    apply slots
    simpa [Index] using h _ hv v.2
  choose f hf using hs
  let L := code_length P Q dp dq
  let row (u : Σ i, Fin (arity P Q n i)) := f (code P Q u.1) (L u.1) (tag u.1,u.2)
  have hr (u : Σ i, Fin (arity P Q n i)) : decode J (row u) = code P Q u.1 :=
    hf _ _ _
  have inj : Function.Injective row := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hv : code P Q i = code P Q j := (hr ⟨i,x⟩).symm.trans
      ((congrArg (decode J) he).trans (hr ⟨j,y⟩))
    have htag : tag i = tag j := by
      have aux {u v : Code k} (hu : u.1.length ≤ d) (hv : v.1.length ≤ d)
          (x : Fin (n u.1.length)) (y : Fin (n v.1.length))
          (h : u = v) (hh : f u hu (tag i,x) = f v hv (tag j,y)) : tag i = tag j := by
        subst v
        exact (Prod.mk.inj ((f u hu).injective hh)).1
      exact aux (L i) (L j) x y hv he
    obtain rfl := ht i j (congrArg Prod.fst hv) htag
    have hxy : x = y := (Prod.mk.inj ((f _ (L i)).injective he)).2
    rw [hxy]
  exact ⟨⟨row,inj⟩,fun u => (decode_spec r (row u)).trans (congrArg (evaluate r) (hr u))⟩

end
end Projections.Joint
