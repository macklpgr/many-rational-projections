import Projections.Frame
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Separation of a one-parameter family

We prove that the numerator and denominator have no common zero,
then clear the denominators of a polynomial Bézout certificate. This
gives a constant independent of the specialization parameter.
-/
open Finset Polynomial
noncomputable section
namespace Projections.Frame
variable {k D t : ℕ}

section Disjoint
variable {F : Type*} [CommRing F] [IsDomain F] [CharZero F] {x : F}

private lemma V_at_zero (hk : 0 < k) : V k D (0 : F) ≠ 0 := by
  have hv : V k D (0 : F) = (-1 : F)^D * ↑(∑ i ∈ range k, (i+2)^D) := by
    simp only [V,b,p,q,zero_pow (by decide : 2 ≠ 0),zero_add,zero_sub,mul_zero,
      add_zero,one_pow,one_mul,prod_const_one,mul_one,Nat.cast_sum,Nat.cast_pow,mul_sum]
    exact sum_congr rfl fun i _ => by rw [←mul_pow,neg_one_mul]
  have hs : 0 < ∑ i ∈ range k, (i+2)^D :=
    sum_pos (fun i _ => by positivity) (nonempty_range_iff.mpr hk.ne')
  rw [hv]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Nat.cast_ne_zero.mpr hs.ne')

private lemma p_at_q {i : ℕ} (hi : q x i = 0) : p x i ≠ 0 := by
  intro hp
  unfold p at hp
  unfold q b at hi
  have h : ((↑(i+2 : ℕ) : F)+1) * (x+1) = 0 := by linear_combination hi - hp
  have hn : ((↑(i+2 : ℕ) : F)+1) ≠ 0 := by
    rw [←Nat.cast_add_one]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hx := (mul_eq_zero.mp h).resolve_left hn
  have hx' : x = -1 := eq_neg_of_add_eq_zero_left hx
  have he : (1 : F) = ↑(i+2 : ℕ) := by simpa [hx'] using sub_eq_zero.mp hp
  have he' : 1 = i+2 := by exact_mod_cast he
  omega

private lemma other_q (hx : x ≠ 0) {i : ℕ} (hi : q x i = 0) {j : ℕ}
    (hne : j ≠ i) : q x j ≠ 0 := by
  intro hj
  have he : ((↑(j+2 : ℕ) : F) - ↑(i+2 : ℕ)) * x = 0 := by
    unfold q at hi hj
    linear_combination hj - hi
  have h := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hx)
  exact hne (Nat.add_right_cancel (Nat.cast_injective h))

private lemma W_or_V (hx : x ≠ 0) (hb : b x ≠ 0) (hd : 0 < D) :
    W k D x ≠ 0 ∨ V k D x ≠ 0 := by
  by_cases hq : ∀ i ∈ range k, q x i ≠ 0
  · exact Or.inl (mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hx))
      (prod_ne_zero_iff.mpr (fun i hi => pow_ne_zero _ (hq i hi))))
  right
  push Not at hq
  obtain ⟨i,hi,hq⟩ := hq
  unfold V
  apply mul_ne_zero (pow_ne_zero _ hb)
  rw [sum_eq_single_of_mem i hi]
  · exact mul_ne_zero (pow_ne_zero _ (p_at_q hq)) <| prod_ne_zero_iff.mpr
      fun j hj => pow_ne_zero _ (other_q hx hq (mem_erase.mp hj).1)
  · intro j _ hji
    have he : ∏ l ∈ (range k).erase j, q x l ^ D = 0 :=
      prod_eq_zero_iff.mpr ⟨i,mem_erase.mpr ⟨Ne.symm hji,hi⟩,by rw [hq,zero_pow hd.ne']⟩
    rw [he,mul_zero]

private lemma common_zero (hk : 0 < k) (hd : 0 < D) (x : F) :
    U k D x ≠ 0 ∨ Z k D x ≠ 0 := by
  by_cases hx : x = 0
  · subst x
    right
    have hw : W k D (0 : F) = 0 := by simp [W,a,zero_pow hd.ne']
    simpa [Z,hw,b] using (V_at_zero (D:=D) (F:=F) hk)
  have ha : a x ≠ 0 := pow_ne_zero 2 hx
  by_cases hc : x ^ 2 + 1 = 0
  · left
    have hq (i : ℕ) : q x i ≠ 0 := by
      have he : q x i = ↑(i+2+1 : ℕ) * x := by
        unfold q b
        rw [Nat.cast_add_one (i+2)]
        linear_combination hc
      rw [he]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hx
    have hw : W k D x ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ha) (prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hq i)))
    have hu : U k D x = W k D x := by
      have h₁ : b x = x := by unfold b; linear_combination hc
      unfold U a
      rw [h₁]
      linear_combination -(W k D x) * hc
    rwa [hu]
  by_contra! h
  obtain ⟨hu,hz⟩ := h
  unfold U at hu
  unfold Z at hz
  have h₁ : b x * (W k D x + V k D x) = 0 := by
    apply (mul_eq_zero.mp (show (x^2+1) * (b x * (W k D x + V k D x)) = 0 from
      by linear_combination x*hu + hz)).resolve_left hc
  have h₂ : 2*W k D x + V k D x = 0 := by
    rw [h₁,zero_mul,zero_sub,neg_eq_zero] at hu
    exact (mul_eq_zero.mp hu).resolve_left ha
  by_cases hb : b x = 0
  · have hv : V k D x = 0 := by simp [V,hb,zero_pow hd.ne']
    have hw : W k D x ≠ 0 := by
      apply mul_ne_zero (pow_ne_zero _ ha)
      refine prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_
      unfold q
      rw [hb,zero_add]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hx
    rw [hv,add_zero] at h₂
    exact mul_ne_zero two_ne_zero hw h₂
  have he := (mul_eq_zero.mp h₁).resolve_left hb
  rcases W_or_V (k:=k) hx hb hd with hw|hv
  · exact hw (by linear_combination h₂ - he)
  · exact hv (by linear_combination 2*he - h₂)

end Disjoint

private lemma coprime (hk : 0 < k) (hd : 0 < D) :
    IsCoprime (U k D (X : ℚ[X])) (Z k D (X : ℚ[X])) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero]
  intro F _ _ _ x
  let _ : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  simpa only [U,Z,W,V,p,q,a,b,map_add,map_mul,map_pow,map_sub,map_prod,map_sum,map_one,
    map_natCast,map_ofNat,aeval_X] using common_zero hk hd x

/-- A common denominator for every integer specialization. -/
private lemma clear_eval (f : ℚ[X]) :
    ∃ m : ℕ, 0 < m ∧ ∀ t : ℕ, ∃ w : ℤ, (m:ℚ) * aeval (t:ℚ) f = (w:ℚ) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨m,hm,hf⟩ := hf
    obtain ⟨n,hn,hg⟩ := hg
    refine ⟨m*n,by positivity,fun t => ?_⟩
    obtain ⟨u,hu⟩ := hf t
    obtain ⟨v,hv⟩ := hg t
    refine ⟨n*u + m*v,?_⟩
    rw [map_add]
    push_cast
    rw [←hu,←hv]
    ring
  | monomial i r =>
    refine ⟨r.den,r.den_pos,fun t => ⟨r.num * (t:ℤ)^i,?_⟩⟩
    rw [aeval_monomial, show algebraMap ℚ ℚ r = r by rfl,←mul_assoc,Rat.den_mul_eq_num]
    push_cast
    rfl

private lemma Z_lower (ht : k+3 ≤ t) : (t:ℚ) ^ S k D ≤ Z k D (t:ℚ) := by
  have hq (i : ℕ) : (t:ℚ)^2 ≤ q (t:ℚ) i := by
    unfold q b
    have h : 0 ≤ (↑(i+2:ℕ) : ℚ) * (t:ℚ) := by positivity
    linarith [Nat.cast_nonneg (α:=ℚ) t]
  have hp (i : ℕ) (hi : i ∈ range k) : 0 ≤ p (t:ℚ) i := by
    apply sub_nonneg.mpr
    have hi' := mem_range.mp hi
    have ht' : t ≤ t^2 := by nlinarith
    exact_mod_cast (show i+2 ≤ t^2 from by omega)
  have hpq (i : ℕ) : 0 ≤ q (t:ℚ) i := (sq_nonneg _).trans (hq i)
  have hw : 0 ≤ W k D (t:ℚ) :=
    mul_nonneg (pow_nonneg (sq_nonneg _) _) (prod_nonneg fun i _ => pow_nonneg (hpq i) _)
  have hb : 0 ≤ b (t:ℚ) := by unfold b; positivity
  have hv : 0 ≤ V k D (t:ℚ) :=
    mul_nonneg (pow_nonneg hb _) (sum_nonneg fun i hi =>
      mul_nonneg (pow_nonneg (hp i hi) _) (prod_nonneg fun j _ => pow_nonneg (hpq j) _))
  have hl : (t:ℚ)^(2*(k+1)*D) ≤ W k D (t:ℚ) := by
    have hprod : (∏ _i ∈ range k, ((t:ℚ)^2)^D) ≤ ∏ i ∈ range k, q (t:ℚ) i ^ D :=
      prod_le_prod (fun _ _ => by positivity)
        (fun i _ => pow_le_pow_left₀ (sq_nonneg _) (hq i) D)
    rw [prod_const,card_range] at hprod
    unfold W a
    rw [show 2*(k+1)*D = 2*D + 2*D*k by ring,pow_add,pow_mul _ (2*D) k, pow_mul _ 2 D]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  have hle : (t:ℚ)^(2*(k+1)*D) ≤ 2 * W k D (t:ℚ) + V k D (t:ℚ) := by linarith
  unfold S Z a
  calc
    _ = (t:ℚ)^2 * (t:ℚ)^(2*(k+1)*D) * (t:ℚ) := by rw [pow_add]; ring
    _ ≤ (t:ℚ)^2 * (2 * W k D (t:ℚ) + V k D (t:ℚ)) * (t:ℚ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (sq_nonneg _)) (by positivity)
    _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hb (add_nonneg hw hv))

theorem Z_pos {k D t : ℕ} (ht : k+3 ≤ t) : 0 < Z k D (t:ℚ) := by
  have ht' : 0 < t := by omega
  exact lt_of_lt_of_le (by positivity) (Z_lower ht)

/-- A uniform separation constant for the integer family. -/
theorem bezout {k D : ℕ} (hk : 0 < k) (hd : 0 < D) :
    ∃ C : ℕ, 0 < C ∧ ∀ t : ℕ, k+3 ≤ t → Witness k D t C := by
  obtain ⟨f,g,hfg⟩ := coprime hk hd
  obtain ⟨m,hm,hf⟩ := clear_eval f
  obtain ⟨n,hn,hg⟩ := clear_eval g
  refine ⟨m*n,by positivity,fun t ht x y he hx => ?_⟩
  obtain ⟨u,hu⟩ := hf t
  obtain ⟨v,hv⟩ := hg t
  have hbez : aeval (t:ℚ) f * U k D (t:ℚ) + aeval (t:ℚ) g * Z k D (t:ℚ) = 1 := by
    simpa only [U,Z,W,V,p,q,a,b,map_add,map_mul,map_pow,map_sub,map_prod,map_sum,map_one,
      map_natCast,map_ofNat,aeval_X] using congrArg (aeval (t:ℚ)) hfg
  let l : ℤ := m*v*x - n*u*y
  have hl : Z k D (t:ℚ) * (l:ℚ) = (↑(m*n:ℕ):ℚ) * (x:ℚ) := by
    unfold l
    push_cast
    rw [←hu,←hv]
    linear_combination (m:ℚ)*n*x*hbez - (m:ℚ)*n*aeval (t:ℚ) f * he
  have hl' : l ≠ 0 := by
    intro h
    rw [h,Int.cast_zero,mul_zero] at hl
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by positivity))
      (Int.cast_ne_zero.mpr hx) hl.symm
  have hl1 : (1:ℚ) ≤ |(l:ℚ)| := by exact_mod_cast Int.one_le_abs hl'
  have hz := Z_pos (D:=D) ht
  have hle : (t:ℚ) ^ S k D ≤ (↑(m*n:ℕ):ℚ)*↑x.natAbs := by
    calc
      _ ≤ Z k D (t:ℚ) := Z_lower ht
      _ ≤ Z k D (t:ℚ) * |(l:ℚ)| := le_mul_of_one_le_right hz.le hl1
      _ = |Z k D (t:ℚ) * (l:ℚ)| := by rw [abs_mul,abs_of_pos hz]
      _ = _ := by
        rw [hl,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        congr 1
        rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast hle

end Projections.Frame
