import Projections.Frame

/-!
# Exact positive complexity of the projective family

All slopes have a common denominator L = a ∏ qᵢ. Any value of total
degree d clears with L^d. A smaller quotient would give a short integral
relation for the original output pair, contrary to the witness.
-/

open Finset Slopes Slopes.Strips
noncomputable section
namespace Projections.Frame

variable {k D t d i j : ℕ}

private lemma qpos (t i : ℕ) : 0 < q (t:ℚ) i := by unfold q b; positivity

private lemma big (ht : k+3 ≤ t) : 1 ≤ (t:ℚ) := by
  exact_mod_cast (show 1 ≤ t by omega)

private lemma ppos (ht : k+3 ≤ t) (hi : i < k) : 0 < p (t:ℚ) i := by
  have hl : ((i+2:ℕ):ℚ) < (t:ℚ) := by exact_mod_cast (show i+2<t by omega)
  unfold p
  nlinarith [big ht]

private lemma r_range (ht : k+3 ≤ t) (hi : i < k) : 0 < r t i ∧ r t i < 1 := by
  have ht' : 0 < (t:ℚ) := zero_lt_one.trans_le (big ht)
  have ha : 0 < a (t:ℚ) := by unfold a; positivity
  have hb : 0 < b (t:ℚ) := by unfold b; positivity
  have hp := ppos ht hi
  have hq := qpos t i
  unfold r
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  have e : p (t:ℚ) i < a (t:ℚ) := by unfold p a; linarith [show 0 < (↑(i+2:ℕ):ℚ) by positivity]
  have f : b (t:ℚ) < q (t:ℚ) i := by
    unfold q
    exact lt_add_of_pos_right _ (by positivity)
  calc
    _ < b (t:ℚ) * a (t:ℚ) := mul_lt_mul_of_pos_left e hb
    _ = _ := mul_comm _ _
    _ < _ := mul_lt_mul_of_pos_left f ha

private lemma r_dec (ht : k+3 ≤ t) (h : i < j) (hj : j < k) : r t j < r t i := by
  have ht' : 0 < (t:ℚ) := zero_lt_one.trans_le (big ht)
  have ha : 0 < a (t:ℚ) := by unfold a; positivity
  have hb : 0 < b (t:ℚ) := by unfold b; positivity
  have hp := ppos ht hj
  have hp' := ppos ht (h.trans hj)
  have hq := qpos t i
  have hq' := qpos t j
  have hn : (↑(i+2:ℕ):ℚ) < (↑(j+2:ℕ):ℚ) := by exact_mod_cast Nat.add_lt_add_right h 2
  have e : p (t:ℚ) j < p (t:ℚ) i := sub_lt_sub_left hn _
  have f : q (t:ℚ) i < q (t:ℚ) j := add_lt_add_right (mul_lt_mul_of_pos_right hn ht') _
  unfold r
  calc
    _ < b (t:ℚ) * p (t:ℚ) i / (a (t:ℚ) * q (t:ℚ) j) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left e hb) (by positivity)
    _ < _ := div_lt_div_of_pos_left (by positivity) (by positivity) (mul_lt_mul_of_pos_left f ha)

private lemma valid_slopes (ht : k+3 ≤ t) :
    (slopes k t).Nodup ∧ ∀ z ∈ slopes k t, 0 < z ∧ z < 1 := by
  refine ⟨List.Nodup.map_on ?_ List.nodup_range, ?_⟩
  · intro i hi j hj he
    have h₁ := List.mem_range.mp hi
    have h₂ := List.mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((r_dec ht h h₂).ne he.symm)
    · exact h
    · exact False.elim ((r_dec ht h h₁).ne he)
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact r_range ht (List.mem_range.mp hi)

private lemma wpos (D : ℕ) (ht : k+3 ≤ t) : 0 < W k D (t:ℚ) := by
  have ht' : 0 < (t:ℚ) := zero_lt_one.trans_le (big ht)
  unfold W a
  exact mul_pos (by positivity) (prod_pos (fun i _ => pow_pos (qpos t i) D))

private lemma v_eval (D : ℕ) (ht : k+3 ≤ t) :
    V k D (t:ℚ) = W k D (t:ℚ) * ∑ i ∈ range k, r t i ^ D := by
  have ht' : 0 < (t:ℚ) := zero_lt_one.trans_le (big ht)
  have ha : a (t:ℚ) ≠ 0 := by unfold a; positivity
  rw [V, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hq := (qpos t i).ne'
  rw [W,← mul_prod_erase _ _ hi, r, div_pow, mul_pow, mul_pow]
  field_simp

private lemma sum_eval (hd : 0 < D) {c : ℚ} (hc : Eval [] D D c) (k t : ℕ) :
    Eval (slopes k t) D D (c + ∑ i ∈ range k, r t i ^ D) := by
  have aux (l : List ℕ) : Eval (l.map (r t)) D D (c + (l.map (fun i => r t i ^ D)).sum) := by
    induction l with
    | nil => simpa using hc
    | cons i l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,add_comm (r t i ^ D),← add_assoc]
      exact eval_adjoin _ hd ih
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  exact aux (List.range k)

private lemma ratio_and_order (hd : 0 < D) (ht : k+3 ≤ t) :
    Ratio (slopes k t) (target k D t) D ∧
      1 < target k D t ∧ 0 < W k D (t:ℚ) + V k D (t:ℚ) := by
  let z := ∑ i ∈ range k, r t i ^ D
  have hz : 0 ≤ z := sum_nonneg fun i hi =>
    pow_nonneg (r_range ht (mem_range.mp hi)).1.le _
  have hw := wpos D ht
  have hv : V k D (t:ℚ) = W k D (t:ℚ) * z := v_eval D ht
  have hpos : 0 < W k D (t:ℚ) + V k D (t:ℚ) := by rw [hv]; positivity
  have he : target k D t = (2+z)/(1+z) := by
    rw [target,hv]
    have hg : 0 < W k D (t:ℚ) + W k D (t:ℚ) * z := by positivity
    rw [div_eq_div_iff hg.ne' (by positivity)]
    ring
  have h2 : Eval [] D D 2 := by
    rw [Eval]
    exact ⟨2, by rw [abs_of_pos (by decide : (0:ℤ)<2)]
                 simpa using pow_le_pow_right₀ (by decide : (1:ℤ)≤2) hd, by norm_num⟩
  refine ⟨⟨2+z,1+z,sum_eval hd h2 k t,sum_eval hd (eval_one [] D D) k t,
    by positivity, he⟩,?_,hpos⟩
  rw [he,one_lt_div (by positivity)]
  linarith

/-- A common denominator for the inputs suffices at the total degree. -/
private lemma clear_eval {L : ℤ} {R : List ℚ} {x : ℚ} {h : ℕ}
    (hL : ∀ z ∈ R, ∃ m : ℤ, L * z = (m:ℚ)) (hx : Eval R d h x) :
    ∃ m : ℤ, (L:ℚ)^d * x = (m:ℚ) := by
  induction R generalizing d x with
  | nil =>
    rw [Eval] at hx
    obtain ⟨u,_,rfl⟩ := hx
    exact ⟨L^d*u, by push_cast; rfl⟩
  | cons z R ih =>
    rw [Eval] at hx
    obtain ⟨n,f,hn,hf,rfl⟩ := hx
    obtain ⟨u,hu⟩ := hL z (List.mem_cons_self ..)
    have ha (i : ℕ) (hi : i < n) := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) (hf i hi)
    choose! g hg using ha
    refine ⟨∑ i ∈ range n, u^i * g i, ?_⟩
    rw [mul_sum,Int.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    have hil := mem_range.mp hi
    rw [Int.cast_mul,Int.cast_pow,← hu,← hg i hil,mul_pow]
    have he : (L:ℚ)^d = (L:ℚ)^i * L^(d-i) := by rw [←pow_add,Nat.add_sub_of_le (by omega : i ≤ d)]
    rw [he]
    ring

private lemma size_eval {R : List ℚ} {x : ℚ} {h : ℕ}
    (hr : ∀ z ∈ R, |z| ≤ 1) (hx : Eval R d h x) (hd : d ≤ D) (hh : h ≤ D) :
    |x| ≤ (D+1:ℚ)^R.length * 2^D := by
  induction R generalizing d x with
  | nil =>
    rw [Eval] at hx
    obtain ⟨u,hu,rfl⟩ := hx
    simp only [List.length_nil,pow_zero,one_mul]
    exact (show |(u:ℚ)| ≤ 2^h by exact_mod_cast hu).trans (pow_le_pow_right₀ (by norm_num) hh)
  | cons z R ih =>
    rw [Eval] at hx
    obtain ⟨n,f,hn,hf,rfl⟩ := hx
    apply (abs_sum_le_sum_abs ..).trans
    have hl (i : ℕ) (hi : i ∈ range n) : |z^i * f i| ≤ (D+1:ℚ)^R.length * 2^D := by
      rw [abs_mul,abs_pow]
      apply le_trans (mul_le_of_le_one_left (abs_nonneg _) <|
        pow_le_one₀ (abs_nonneg _) (hr _ (List.mem_cons_self ..)))
      exact ih (fun y hy => hr y (List.mem_cons_of_mem _ hy)) (hf i (mem_range.mp hi)) (by omega)
    apply (sum_le_sum hl).trans
    rw [sum_const,card_range,nsmul_eq_mul,List.length_cons,pow_succ',mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hn.trans (Nat.succ_le_succ hd)

private def denom (k t : ℕ) : ℤ := a (t:ℤ) * ∏ i ∈ range k, q (t:ℤ) i

private lemma denom_cast (k t : ℕ) :
    (denom k t:ℚ) = a (t:ℚ) * ∏ i ∈ range k, q (t:ℚ) i := by
  simp [denom,a,q,b,Int.cast_prod]

private lemma denom_pos (ht : k+3 ≤ t) : 0 < (denom k t:ℚ) := by
  have ht' : 0 < (t:ℚ) := zero_lt_one.trans_le (big ht)
  rw [denom_cast,a]
  exact mul_pos (by positivity) (prod_pos (fun i _ => qpos t i))

private lemma denom_clears (ht : k+3 ≤ t) :
    ∀ z ∈ slopes k t, ∃ m : ℤ, (denom k t:ℚ) * z = (m:ℚ) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have hq := (qpos t i).ne'
  have ht' : 0 < (t:ℚ) := zero_lt_one.trans_le (big ht)
  have ha : a (t:ℚ) ≠ 0 := by unfold a; positivity
  refine ⟨b (t:ℤ) * p (t:ℤ) i * ∏ j ∈ (range k).erase i, q (t:ℤ) j,?_⟩
  rw [denom_cast,← mul_prod_erase _ _ (mem_range.mpr (List.mem_range.mp hi)),r]
  have he : a (t:ℚ) * (q (t:ℚ) i * ∏ j ∈ (range k).erase i, q (t:ℚ) j) *
      (b (t:ℚ) * p (t:ℚ) i / (a (t:ℚ) * q (t:ℚ) i)) =
      b (t:ℚ) * p (t:ℚ) i * ∏ j ∈ (range k).erase i, q (t:ℚ) j := by field_simp
  rw [he]
  simp [q,p,b,Int.cast_prod]

private lemma bbound (ht : k+3 ≤ t) : b (t:ℚ) ≤ 3*(t:ℚ)^2 := by
  unfold b
  nlinarith [big ht]

private lemma denom_size (ht : k+3 ≤ t) :
    (denom k t:ℚ) ≤ 4^k * (t:ℚ)^(2*(k+1)) := by
  have ht' : 0 < (t:ℚ) := zero_lt_one.trans_le (big ht)
  have hq (i : ℕ) (hi : i ∈ range k) : q (t:ℚ) i ≤ 4*(t:ℚ)^2 := by
    have hi' : (↑(i+2:ℕ):ℚ) ≤ (t:ℚ) := by
      exact_mod_cast (show i+2 ≤ t by have := mem_range.mp hi; omega)
    unfold q
    nlinarith [bbound ht,mul_le_mul_of_nonneg_right hi' ht'.le]
  rw [denom_cast,a]
  apply (mul_le_mul_of_nonneg_left (prod_le_prod (fun i _ => (qpos t i).le) hq)
    (sq_nonneg (t:ℚ))).trans_eq
  rw [prod_const,card_range,mul_pow,pow_mul,pow_succ]
  ring

private def coeffBound (k D : ℕ) := (4^k)^D * ((D+1)^k * 2^D)

private lemma cleared_size {x : ℚ} {m : ℤ} (ht : k+3 ≤ t) (hd : d ≤ D)
    (hx : Eval (slopes k t) d d x) (he : (denom k t:ℚ)^d*x = m) :
    |(m:ℚ)| ≤ (coeffBound k D:ℚ) * (t:ℚ)^(2*(k+1)*d) := by
  have hr : ∀ z ∈ slopes k t, |z| ≤ 1 := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := (valid_slopes ht).2 z hz
    rw [abs_of_pos h₁]
    exact h₂.le
  have hx' := size_eval hr hx hd hd
  rw [slopes,List.length_map,List.length_range] at hx'
  have hl := denom_pos ht
  have hm : ((4:ℚ)^k)^d ≤ ((4:ℚ)^k)^D :=
    pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hd
  rw [←he,abs_mul,abs_of_pos (pow_pos hl d)]
  apply (mul_le_mul (pow_le_pow_left₀ hl.le (denom_size ht) d) hx'
    (abs_nonneg _) (by positivity)).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ ((t:ℚ)^(2*(k+1)))^d)) (by positivity)).trans_eq
  rw [←pow_mul, coeffBound]
  push_cast
  ring

private lemma relation {P Q : ℤ} (he : target k D t * Q = (P:ℚ))
    (hpos : 0 < W k D (t:ℚ) + V k D (t:ℚ)) :
    U k D (t:ℚ) * (b (t:ℚ)*Q + a (t:ℚ)*P*t) +
      Z k D (t:ℚ) * (a (t:ℚ)*P - b (t:ℚ)*Q*t) = 0 := by
  rw [target,div_mul_eq_mul_div] at he
  have h := (div_eq_iff hpos.ne').mp he
  rw [U,Z]
  linear_combination -a (t:ℚ) * b (t:ℚ) * (1+(t:ℚ)^2) * h

private lemma xbound {P Q : ℤ} (ht : k+3 ≤ t)
    (hp : |(P:ℚ)| ≤ (coeffBound k D:ℚ) * (t:ℚ)^(2*(k+1)*d))
    (hq : |(Q:ℚ)| ≤ (coeffBound k D:ℚ) * (t:ℚ)^(2*(k+1)*d)) :
    (b (t:ℤ)*Q + a (t:ℤ)*P*t).natAbs ≤ 4 * coeffBound k D * t ^ S k d := by
  have ht' : 0 < (t:ℚ) := zero_lt_one.trans_le (big ht)
  have hb : b (t:ℚ) ≤ 3*(t:ℚ)^3 := by
    apply (bbound ht).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (big ht) (by decide : 2 ≤ 3)) (by positivity)
  have hbb : 0 < b (t:ℚ) := by unfold b; positivity
  have hl : |b (t:ℚ)*Q + a (t:ℚ)*P*t| ≤ 4 * (coeffBound k D:ℚ) * (t:ℚ)^S k d := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hbb,abs_of_pos ht',a,abs_of_nonneg (sq_nonneg (t:ℚ))]
    apply (add_le_add (mul_le_mul hb hq (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) ht'.le)).trans_eq
    rw [S,pow_add]
    ring
  have he : |(b (t:ℤ)*Q + a (t:ℤ)*P*t:ℤ)| ≤ ((4 * coeffBound k D * t ^ S k d : ℕ):ℤ) := by
    unfold a b at hl ⊢
    exact_mod_cast hl
  rw [← Int.natCast_natAbs] at he
  exact_mod_cast he

private lemma no_smaller {C : ℕ} (ht : k+3 ≤ t) (hc : C*(4*coeffBound k D) < t)
    (hd : d < D) (hw : Witness k D t C) : ¬ Ratio (slopes k t) (target k D t) d := by
  rintro ⟨u,v,hu,hv,hv0,he⟩
  obtain ⟨P,hp⟩ := clear_eval (denom_clears ht) hu
  obtain ⟨Q,hq⟩ := clear_eval (denom_clears ht) hv
  have hQ : (Q:ℚ) ≠ 0 := by rw [←hq]; exact mul_ne_zero (pow_ne_zero _ (denom_pos ht).ne') hv0
  have hPQ : target k D t * Q = (P:ℚ) := by
    rw [←hp,←hq,mul_left_comm,(eq_div_iff hv0).mp he]
  obtain ⟨_,htgt,hpos⟩ := ratio_and_order (by omega : 0 < D) ht
  let x : ℤ := b (t:ℤ)*Q + a (t:ℤ)*P*t
  let y : ℤ := a (t:ℤ)*P - b (t:ℤ)*Q*t
  have hxy : U k D (t:ℚ) * x + Z k D (t:ℚ) * y = 0 := by
    simpa [x,y,a,b] using relation hPQ hpos
  have hx : x ≠ 0 := by
    have hr : (x:ℚ) = (b (t:ℚ) + a (t:ℚ) * target k D t * t) * Q := by
      have he' : (x:ℚ) = b (t:ℚ)*Q + a (t:ℚ)*P*t := by simp [x,a,b]
      rw [he',←hPQ]
      ring
    have hh : 0 < target k D t := zero_lt_one.trans htgt
    have hx' : (x:ℚ) ≠ 0 := by rw [hr]; exact mul_ne_zero (by unfold a b; positivity) hQ
    exact_mod_cast hx'
  have hl := hw x y hxy hx
  have hxb : x.natAbs ≤ 4*coeffBound k D*t^S k d :=
    xbound ht (cleared_size ht hd.le hu hp) (cleared_size ht hd.le hv hq)
  have he' : S k d + 1 ≤ S k D := by
    unfold S
    have hi := Nat.mul_le_mul_left (2*(k+1)) hd
    rw [Nat.mul_succ] at hi
    omega
  apply (not_lt_of_ge hl)
  calc
    _ ≤ C * (4*coeffBound k D*t^S k d) := Nat.mul_le_mul_left C hxb
    _ = C * (4*coeffBound k D) * t^S k d := (mul_assoc ..).symm
    _ < t * t^S k d := Nat.mul_lt_mul_of_pos_right hc (pow_pos (by omega : 0 < t) _)
    _ = t^(S k d + 1) := (pow_succ' ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by omega) he'

/-- Every sufficiently large parameter with the stated height witness
gives a configuration at exactly the prescribed complexity. -/
theorem exact_family {k D C : ℕ} (_hk : 0 < k) (hd : 0 < D) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, Witness k D t C →
      Slopes.Strips.Instance k D (slopes k t) (target k D t) := by
  refine ⟨k+3+C*(4*coeffBound k D), ?_⟩
  intro t h hw
  have ht : k+3 ≤ t := by omega
  obtain ⟨hn,hr⟩ := valid_slopes ht
  obtain ⟨hu,hs,_⟩ := ratio_and_order hd ht
  refine ⟨by simp [slopes], hn, fun z hz => ⟨(hr z hz).1.ne',(hr z hz).2.ne⟩,
    ⟨(zero_lt_one.trans hs).ne',hs.ne',?_⟩,hd,hu,?_⟩
  · intro hmem
    exact (not_lt_of_ge hs.le) (hr _ hmem).2
  · intro d _ hlt
    exact no_smaller ht (by omega) hlt hw

end Projections.Frame
