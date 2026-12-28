/- Shared-input affine estimate. No regularity or nondegeneracy is
   imposed on the coefficient maps. -/
import Projections.JointMixed

namespace Projections.Joint
open SlopesFinite SlopesFinite.State SlopesFinite.Polynomial SlopesFinite.Recover
  ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section
variable {G ι A : Type} [AddCommGroup G] [Fintype ι] [DecidableEq ι] [Fintype A]
attribute [local instance] State.finite

omit [AddCommGroup G] in
theorem same_coord (p : Law A) (z : A → G) (i : ι) :
    SameLaw (piLaw (fun _ : ι => p)) p (fun w => z (w i)) z := by
  classical
  intro v
  simpa [fiber] using expect_coordinate (fun _ : ι => p) i (fun w => if z w = v then 1 else 0)

theorem difference (Z : State G) (b : Bool) (i : ι) :
    entropy (prod (prod Z.law Z.law) (piLaw (fun _ : ι => Z.law)))
      (fun w => -chooseInput Z.value b w.1 + Z.value (w.2 i)) - Z.H0 =
      gain Z (AddMonoidHom.id G) := by
  let p := Z.law
  let z := Z.value
  let q := prod p p
  let Q := piLaw (fun _ : ι => p)
  have hb : SameLaw q p (chooseInput z b) z := by
    cases b
    · exact marginalL p p z
    · exact sameLaw_right p p z
  have he : SameLaw (prod q Q) q (split (chooseInput z b) (fun w => z (w i))) (split z z) := by
    rintro ⟨a,c⟩
    rw [fiber_split,fiber_split,hb a,same_coord p z i c]
  let F := fun w : G × G => w.1 - w.2
  let X := F ∘ split (chooseInput z b) (fun w : ι → Z.Ω => z (w i))
  have ht : entropy (prod q Q) X = entropy q (F ∘ split z z) :=
    entropy_eq_of_sameLaw _ _ _ _ (sameLaw_comp _ _ _ _ he F)
  unfold gain
  refine congrArg (· - Z.H0) (Eq.trans ?_ ht)
  apply H_recode
  intro v w _
  have eq (u : (Z.Ω × Z.Ω) × (ι → Z.Ω)) :
      -chooseInput Z.value b u.1 + Z.value (u.2 i) = -X u := by
    dsimp [X,F,split,z]
    abel
  rw [eq,eq,neg_inj]

theorem signed_bound (Z : State G) (a : ι → G →+ G) (b t : ι → Bool) :
    entropy (prod Z.law Z.law)
      (fun w => ∑ i, signed (b i) (a i) (chooseInput Z.value (t i) w)) - Z.H0 ≤
        (∑ i, gain Z (a i)) + (Fintype.card ι:ℝ)*gain Z (AddMonoidHom.id G) := by
  let p := Z.law
  let z := Z.value
  let q := prod p p
  let Q := piLaw (fun _ : ι => p)
  let f := fun i w => -chooseInput z (t i) w
  let α := fun i => signed (!(b i)) (a i)
  have hs := shared q p f (fun _ => z) (fun _ => ()) (fun _ => ()) α
  have hX : (fun w => ∑ i, α i (f i w)) =
      fun w => ∑ i, signed (b i) (a i) (chooseInput Z.value (t i) w) := by
    funext w
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [α,f,z]
    cases b i <;> simp [signed]
  rw [hX] at hs
  let K := fun _ : ι → Z.Ω => fun _ : ι => ()
  have ha : H Q (fun w => ∑ i, α i (z (w i))) K - Z.H0 ≤ ∑ i, gain Z (a i) := by
    apply le_trans _ (mixed Z a (fun i => !(b i)))
    apply sub_le_sub_right
    apply le_of_eq
    apply H_side
    intro v w
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  have hd (i : ι) : H (prod q Q) (fun w => f i w.1 + z (w.2 i)) (split (fun _ => ()) K)
      - H p z (fun _ => ()) = gain Z (AddMonoidHom.id G) := by
    refine Eq.trans ?_ (difference Z (t i) i)
    apply congrArg (· - Z.H0)
    apply H_side
    intro v w
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  change _ ≤ H Q (fun w => ∑ i, α i (z (w i))) K +
    ∑ i, (H (prod q Q) (fun w => f i w.1 + z (w.2 i)) (split (fun _ => ()) K)
      - H p z (fun _ => ())) at hs
  simp_rw [hd,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  unfold entropy
  change H q _ _ - _ ≤ _
  linarith only [hs,ha]

variable {k : ℕ}

theorem short (l : List (Fin k)) (hl : l.length ≤ 1) : l.head?.toList = l := by
  rcases l with _|⟨i,_|⟨j,t⟩⟩
  · rfl
  · rfl
  · simp at hl

theorem letter_value (r : Fin k → G →+ G) (l : List (Fin k)) (hl : l.length ≤ 1) :
    lettersProduct r l = plain r l.head? := by
  have hh := short l hl
  calc
    _ = lettersProduct r l.head?.toList := congrArg _ hh.symm
    _ = _ := by cases l.head? <;> rfl

set_option maxHeartbeats 900000 in
theorem affine (Z : State G) (r : Fin k → G →+ G) (P Q : Poly k)
    (dp : P.totalDegree ≤ 1) (dq : Q.totalDegree ≤ 1)
    (cp : ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2^1)
    (cq : ∀ e ∈ Q.support, (MvPolynomial.coeff e Q).natAbs ≤ 2^1) :
    pairGain Z r P Q ≤ 4 * budget (k+2) Z r := by
  classical
  let l := fun i => (code P Q i).1
  let a := fun i => plain r (l i).head?
  let b := fun i => (code P Q i).2
  have hL (i : Terms P Q) : (l i).length ≤ 1 := code_length P Q dp dq i
  have he : (fun w : Z.Ω × Z.Ω => ∑ i,
      signed (b i) (a i) (chooseInput Z.value (input P Q i) w)) =
      (fun w : G × G => polynomialMap r Q w.1 - polynomialMap r P w.2) ∘
        split Z.value Z.value := by
    funext w
    rw [Function.comp_apply,← code_sum]
    apply Finset.sum_congr rfl
    intro i _
    change signed (b i) (plain r (l i).head?) _ =
      signed (b i) (lettersProduct r (l i)) _
    rw [letter_value r _ (hL i)]
    cases input P Q i <;> rfl
  have hs := signed_bound Z a b (input P Q)
  rw [he] at hs
  apply hs.trans
  obtain ⟨tag,ht⟩ := tag_exists P Q cp cq
  let f := fun i => (tag i,(l i).head?)
  have hf : Function.Injective f := by
    intro i j h
    have e : (l i).head? = (l j).head? := congrArg Prod.snd h
    have h' := congrArg Option.toList e
    rw [short _ (hL i),short _ (hL j)] at h'
    exact ht _ _ h' (congrArg Prod.fst h)
  let g := fun t : Index 1 × Option (Fin k) => gain Z (plain r t.2)
  have hu : (∑ i, gain Z (a i)) ≤ ∑ t, g t := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (Finset.univ.image f)) (f:=g)
      (fun _ _ _ => gain_nonneg _ _)
    rw [Finset.sum_image hf.injOn] at hh
    exact hh
  have hsum : (∑ t, g t) = 4*(gain Z (AddMonoidHom.id G)+ ∑ i, gain Z (r i)) := by
    rw [Fintype.sum_prod_type]
    simp [g,Fintype.sum_option,plain,Index,nsmul_eq_mul]
    ring
  rw [hsum] at hu
  have hn : (Fintype.card (Terms P Q):ℝ) ≤ size k 1 :=
    by exact_mod_cast card_terms P Q dp dq cp cq
  have hh := mul_le_mul_of_nonneg_right hn (gain_nonneg Z (AddMonoidHom.id G))
  unfold size at hh
  unfold budget
  push_cast at hh ⊢
  linarith only [hu,hh]

end
end Projections.Joint
