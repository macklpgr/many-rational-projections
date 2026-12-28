import Projections.ManyStartRateSize
import Projections.ManyStartRateGrowth

/-! A backward induction on powers of two. The product of the regularization
weight t and the error e stays fixed along the induction. -/

noncomputable section
namespace Projections.Many.Start.Rate
open Polar SlopesFinite
attribute [local instance] State.finite

variable {e t : ℝ} {b D : ℕ} {R : List ℚ} {s : ℚ}

private lemma advance (hroot : ShortRoots) (hd : 0 < D) (hratio : Slopes.Ratio R s D)
    (hb : 0 < b) (hbits : 2*(R.length+1) ≤ 2^b)
    (he : 0 < e) (he' : e ≤ 1/4) (ht : 0 < t) (ht' : t ≤ 1)
    (h : 1000000*(b:ℝ) ≤ e*((R.length+1:ℕ):ℝ)*t)
    (hprior : Prior (letters R) s D t e) :
    Bound (letters R) s D t e := by
  let k := R.length+1
  let r := letters R
  have hk : 0 < k := Nat.succ_pos _
  obtain ⟨C,v,m,u,hC,hm,hvm,lift,hsize,hlarge,budget⟩ :=
    plan hroot hk hd hb hbits he he' ht ht' h
  let a := 2*((2*k)^D*C)
  have ha : 2 ≤ a := Nat.le_mul_of_pos_right _ (by positivity)
  intro P
  change P.payoff s ≤ ((k:ℝ)*D)*((1+10*e)*P.cost r D t)
  rw [mul_left_comm,←mul_assoc]
  rcases (P.cost_nonneg r D ht.le).eq_or_lt with hzero|hpos
  · have hcap := P.capped r s hk hd ht
    rw [← hzero,mul_zero] at hcap ⊢
    exact hcap
  by_contra! hviol
  let β := (1+10*e)⁻¹
  have hbpos : 0 < β := by unfold β; positivity
  have hbone : β < 1 := inv_lt_one_of_one_lt₀ (by linarith only [he])
  have inv (p w : ℝ) : (1+10*e)*((k:ℝ)*D)*w < p ↔ (k:ℝ)*D*w < β*p := by
    rw [mul_assoc,show β = (1+10*e)⁻¹ from rfl,lt_inv_mul_iff₀ (by positivity)]
  obtain ⟨Q,hQ,hviol'⟩ := prepare hk hd (by positivity : 0 < 2^u) ht he hbpos hbone
    (s:=s) (r:=r) ⟨P,hpos,(inv _ _).mp hviol⟩
  have hq := (inv _ _).mpr hviol'
  have hpay₀ : ((k:ℝ)*D)*Q.cost r D t ≤ Q.payoff s := by
    rw [mul_assoc] at hq
    exact le_trans (le_mul_of_one_le_left
      (mul_nonneg (by positivity) hQ.pos.le) (by linarith only [he])) hq.le
  have z : Stable Q r s D (2^u) t e :=
    ⟨⟨hQ,⟨0,hk⟩,by simp [r,letters],hd,ht,he,he',hlarge⟩,hpay₀,hprior⟩
  have hpay : Q.payoff s ≤ Q.C/2 + (v:ℝ)*(Q.block r m (a*a^2) - Q.B.h +
      (a:ℝ)*(Q.g (a^2+1)-Q.g (a^2))) := lift Q hd hm hvm hratio
  obtain ⟨_,hdoub,hstep,hfin⟩ := budget
  rw [show 2/(t/(32*e)) = 64*e/t by rw [div_div_eq_mul_div]; ring] at hdoub hstep hfin
  have hctrl := z.control ha hsize hdoub hstep
  have hfinal := mul_le_mul_of_nonneg_right hfin hQ.pos.le
  linarith only [hpay,z.original,mul_le_mul_of_nonneg_left hctrl
    (Nat.cast_nonneg (α:=ℝ) v),hfinal,hq]

/-- The estimate at e=t. At the opposite endpoint of the induction e
is at least 1/16, where positivity alone controls all charges. -/
theorem diagonal (hroot : ShortRoots) (hd : 0 < D) (hratio : Slopes.Ratio R s D)
    (hb : 0 < b) (hbits : 2*(R.length+1) ≤ 2^b)
    (he : 0 < e) (he' : e ≤ 1/8)
    (h : 1000000*(b:ℝ) ≤ e^2*((R.length+1:ℕ):ℝ)) :
    Bound (letters R) s D e e := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near
    (show (1:ℝ) ≤ (1/8)/e by rw [le_div_iff₀ he,one_mul]; exact he')
    (show (1:ℝ)<2 by norm_num)
  have hback (i : ℕ) (hi : i ≤ n)
      (hs : i < n → Bound (letters R) s D (e/2^(i+1)) (2^(i+1)*e)) :
      Bound (letters R) s D (e/2^i) (2^i*e) := by
    have h₂ : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
    have h₁ : 2^i*e ≤ 1/8 :=
      (le_div_iff₀ he).mp ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi).trans hn)
    refine advance hroot hd hratio hb hbits (by positivity)
      (by linarith only [h₁]) (by positivity) ?_ ?_ ?_
    · exact (div_le_self he.le h₂).trans (by linarith only [he'])
    · refine h.trans_eq ?_
      field_simp
    · rcases hi.eq_or_lt with rfl|hi
      · left
        have hh := (div_lt_iff₀ he).mp hn'
        rw [pow_succ] at hh
        linarith only [hh]
      · right
        have hp := hs hi
        rw [pow_succ,show e/(2^i*2) = e/2^i/2 by ring,
          show 2^i*2*e = 2*(2^i*e) by ring] at hp
        exact hp
  have hbnd : Bound (letters R) s D (e/2^0) (2^0*e) :=
    Nat.decreasingInduction' (P:=fun i =>
      Bound (letters R) s D (e/2^i) (2^i*e))
      (fun i hi _ ih => hback i hi.le (fun _ => ih)) (Nat.zero_le n)
      (hback n le_rfl (fun ht => False.elim (lt_irrefl _ ht)))
  simpa only [pow_zero,div_one,one_mul] using hbnd

end Projections.Many.Start.Rate
