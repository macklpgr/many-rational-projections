import Projections.ManyLocalBasic
import AllExponents

/-! Finite marked witnesses in rational vector spaces at arbitrary logarithmic
scales for any number of directions. The selection and tensor power arguments
generalize those of Projections.LocalPower. -/

namespace Projections.ManyLocal
open Finset Real Slopes Slopes.Projections

private lemma violating {R : List ℚ} {s : ℚ} {σ : ℝ} (h : σ < Slopes.Total.SD R s) :
    ∃ A : Points, A.Nonempty ∧ 0 < log (maximum R A) ∧
      σ * log (maximum R A) < log (Slopes.proj s A).card := by
  have least := (least_real R s).1
  have bad : ¬ ∀ A : Points, A.Nonempty →
      ((A.image (Slopes.Information.π (some s))).card : ℝ) ≤ (maximum R A : ℝ)^σ :=
    fun h' => not_le.mpr h (least.2 h')
  push Not at bad
  obtain ⟨A,ha,hbad⟩ := bad
  have hl := lt_of_not_ge fun h' => not_le.mpr hbad
    ((log_card (R := R) (s := s) (σ := σ) ha).mpr h')
  refine ⟨A,ha,?_,hl⟩
  have hup := (log_card (R := R) (s := s) ha).mp (least.1 A ha)
  have hn := log_nonneg (show (1:ℝ) ≤ maximum R A by
    exact_mod_cast (max_pos (R := R) ha : 1 ≤ maximum R A))
  by_contra! hz
  rw [le_antisymm hz hn,mul_zero] at hl hup
  exact not_lt.mpr hup hl

private lemma power_card (t : ℕ) {N : ℕ} (B : Finset ℚ) (hb : B.card ≤ N)
    (Y : Finset (Fin t → ℚ)) (h : ∀ v ∈ Y, ∀ i, v i ∈ B) :
    Y.card ≤ N^t := by
  have hsub : Y ⊆ Fintype.piFinset (fun _ : Fin t => B) :=
    fun v hv => Fintype.mem_piFinset.mpr (h v hv)
  exact (card_le_card hsub).trans ((Fintype.card_piFinset_const B t).le.trans
    (Nat.pow_le_pow_left hb t))

private lemma colors_power {R : List ℚ} (t : ℕ) {A : Points} {N : ℕ} (hi : Inputs R A N)
    (E : Finset ((Fin t → ℚ) × (Fin t → ℚ)))
    (h : ∀ v ∈ E, ∀ i, (v.1 i,v.2 i) ∈ A) :
    Cap (dirs R.get) E (N^t) := by
  refine ⟨by simp [dirs],by simp [dirs],by simp [dirs],?_⟩
  intro j hj
  cases j with
  | none =>
    refine power_card _ _ hi.1 _ ?_
    intro v hv i
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨_,h p hp i,rfl⟩
  | some r =>
    have hr : r = 0 ∨ r = 1 ∨ r ∈ R := by
      simp only [dirs,mem_insert,Option.some.injEq,mem_image,mem_univ,true_and,
        reduceCtorEq,false_or] at hj
      rcases hj with h0|h1|⟨i,rfl⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.get_mem _ _))
    refine power_card _ _ (hi.2 r hr) _ ?_
    intro v hv i
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨_,h p hp i,rfl⟩

private lemma marked {R : List ℚ} (t : ℕ) (s : ℚ) (A : Points) {N : ℕ}
    (hi : Inputs R A N) :
    ∃ E : Finset ((Fin t → ℚ) × (Fin t → ℚ)),
      E.card = (Slopes.proj s A).card^t ∧ Cap (dirs R.get) E (N^t) ∧
      Set.InjOn (fun p : (Fin t → ℚ) × (Fin t → ℚ) => p.1 + s • p.2) ↑E := by
  let B := Slopes.proj s A
  have hsel (y : ↥B) : ∃ x ∈ A, x.1 + s*x.2 = y.val := mem_image.mp y.property
  choose f hf he using hsel
  let g (w : Fin t → ↥B) : (Fin t → ℚ) × (Fin t → ℚ) :=
    (fun i => (f (w i)).1, fun i => (f (w i)).2)
  let out := fun p : (Fin t → ℚ) × (Fin t → ℚ) => p.1 + s • p.2
  have hg (w : Fin t → ↥B) (i : Fin t) : out (g w) i = (w i).val := he _
  have inj : Function.Injective (out ∘ g) := by
    intro v w hvw
    ext i
    exact (hg v i).symm.trans ((congrFun hvw i).trans (hg w i))
  refine ⟨univ.image g, ?_, colors_power t hi _ ?_, ?_⟩
  · rw [card_image_of_injective _ (Function.Injective.of_comp inj),card_univ,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_coe]
  · intro v hv i
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact hf (w i)
  · intro x hx y hy hxy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    exact congrArg g (inj hxy)

/-- A strict violation of the exponent bound leads to marks with injective
target in high dimension and all input sizes bounded by a common N. -/
theorem power (R : List ℚ) (s : ℚ) (L r D : ℝ) (hL : 0 < L)
    (h : (2 - Slopes.Total.SD R s)*L < r) :
    ∃ (t N : ℕ) (d : ℝ) (E : Finset ((Fin t → ℚ) × (Fin t → ℚ))),
      D ≤ d ∧ 0 < N ∧ E.Nonempty ∧ Cap (dirs R.get) E N ∧
      Set.InjOn (fun p : (Fin t → ℚ) × (Fin t → ℚ) => p.1 + s • p.2) ↑E ∧
      log N = L*d ∧ 2*log N - log E.card ≤ r*d := by
  have hσ : 2-r/L < Slopes.Total.SD R s := sub_lt_comm.mp ((lt_div_iff₀ hL).mpr h)
  obtain ⟨A,ha,hlog,hbad⟩ := violating hσ
  let M := maximum R A
  let d₀ := log M/L
  have hd : 0 < d₀ := div_pos hlog hL
  obtain ⟨t,ht⟩ := exists_nat_gt (D/d₀)
  obtain ⟨E,hsize,hu,hinj⟩ := marked t s A
    ((max_iff A M).mp (le_refl (maximum R A)))
  have hN : 0 < M := max_pos ha
  refine ⟨t,M^t,t*d₀,E,((div_lt_iff₀ hd).mp ht).le,pow_pos hN t,?_,hu,hinj,?_,?_⟩
  · rw [← card_pos, hsize]
    exact pow_pos (card_pos.mpr (ha.image _)) _
  · rw [Nat.cast_pow,log_pow]
    unfold d₀
    field_simp
  · rw [hsize,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow]
    have he : r*d₀ = r/L * log M := by unfold d₀; ring
    change (2-r/L) * log M < _ at hbad
    have h0 : 2*log M - log (Slopes.proj s A).card ≤ r*d₀ := by
      linarith only [he,hbad]
    linarith only [mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α := ℝ) t)]

end Projections.ManyLocal
