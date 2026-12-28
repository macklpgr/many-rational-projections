import Projections.ManyStartGrowth
import Projections.ManyLocalPivotBound

/-! An absolute charge, independent even of the deficit tolerance, by
restricting just the vertical marginal and its neighbors. -/

namespace Projections.Many.Start
open Finset Real ManyLocal
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [Module ℚ G] [DecidableEq G]
variable {F : Finset (G × G)} [Nonempty ↥F] {A : Finset G} {N : ℕ} {R : List ℚ}

private lemma avg_one (cap : Cap (dirs R.get) F N) (hy : ∀ p ∈ F, p.2 ∈ A) :
    (marks F).avg (letters R) ≤ log (Local.sz A)+log N-log (Local.sz F) := by
  have h (i : Fin (R.length+1)) : some (letters R i) ∈ dirs R.get := by
    cases i using Fin.cases with
    | zero => exact cap.one
    | succ i => simp [letters,dirs]
  have hf (i : Fin (R.length+1)) :
      (marks F).D (letters R i) ≤ log (Local.sz A)+log N-log (Local.sz F) := by
    let V := F.image (proj (some (letters R i)))
    have hv : V.Nonempty := Nonempty.image (by
      obtain ⟨p⟩ := (inferInstance : Nonempty ↥F)
      exact ⟨p,p.property⟩) _
    have hV : V.card ≤ N := cap.size _ (h i)
    have hT : (marks F).target (letters R i) 1 ≤ log V.card :=
      out_upper (fun p hp => mem_image_of_mem _ hp)
    unfold Sample.D
    rw [joint_exact]
    exact sub_le_sub_right (add_le_add (y_upper hy)
      (hT.trans (log_le_log (Local.sz_pos.mpr hv) (Nat.cast_le.mpr hV)))) _
  unfold Sample.avg
  apply (div_le_iff₀ (by positivity)).mpr
  refine (sum_le_sum (fun i _ => hf i)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

private lemma joint_cap (cap : Cap (dirs R.get) F N) :
    (marks F).joint ≤ 2*log N := by
  have h : Local.sz F ≤ (N:ℝ)^2 := by
    have hp := Local.sz_mono (Pivot.pair_sub F)
    rw [sz_prod] at hp
    rw [sq]
    exact hp.trans (mul_le_mul (Nat.cast_le.mpr cap.x) (Nat.cast_le.mpr cap.y)
      (Local.sz_nonneg _) (by positivity))
  have hf : F.Nonempty := by
    obtain ⟨p⟩ := (inferInstance : Nonempty ↥F)
    exact ⟨p,p.property⟩
  rw [joint_exact]
  simpa only [Local.sz,log_pow,Nat.cast_ofNat] using log_le_log (Local.sz_pos.mpr hf) h

/-- A fixed absolute constant suffices for all input counts, directions
and deficit thresholds. -/
theorem data_uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : List ℚ) (s : ℚ) (L α : ℝ),
      0 < L → α ≤ 1 → (2 - Slopes.Total.SD R s)*L < α →
      ∃ (P : Sample) (d : ℝ), 0 < d ∧
        P.avg (letters R) ≤ α*d ∧ P.C + P.R 2 ≤ C*d ∧
        2*(L*d) - C*d ≤ P.joint ∧ P.joint ≤ 2*(L*d) ∧
        L*d - C*d ≤ P.payoff s := by
  obtain ⟨C,hC,loc⟩ := Pivot.localize_pivot.{0}
  refine ⟨6*C+8,by linarith only [hC],?_⟩
  intro R s L α hl ha hbad
  obtain ⟨r,h₁,h₂⟩ := exists_between hbad
  have hδ := sub_pos.mpr h₂
  obtain ⟨t,N,d,E,hd,hN,hE,cap,hinj,hs,hdef⟩ :=
    power R s L r (max C (2/(α-r))) hl h₁
  obtain ⟨hdC,hd₂⟩ := max_le_iff.mp hd
  have hd₁ := hC.trans hdC
  have hd₀ := zero_lt_one.trans_le hd₁
  have hdc := mul_nonneg (zero_le_one.trans hC) hd₀.le
  obtain ⟨F,A,S,hf,hF,hS,hcost,hlo,hp,hm⟩ :=
    loc _ _ _ N d cap hN hE hdC
      (hdef.trans (mul_le_of_le_one_left hd₀.le (h₂.le.trans ha)))
  let : Nonempty ↥F := hF.to_subtype
  let P := marks F
  have hJ : P.joint = log F.card := joint_exact
  have hAvg := (avg_one (cap.mono hf) (A:=A) (fun p hp => (hS p hp).2.2)).trans hcost
  have hCh : P.C + P.R 2 ≤ 4*(log N+C*d+2)-2*log F.card :=
    charge (fun p h => ⟨(hS p h).1,(hS p h).2.1⟩) hp hm
  have hT : log F.card ≤ P.target s 1 := out_lower (hinj.mono (coe_subset.mpr hf))
  have hju : P.joint ≤ 2*log N := joint_cap (cap.mono hf)
  unfold Local.sz at hlo hAvg
  refine ⟨P,d,hd₀,?_,?_,?_,?_,?_⟩
  · change P.avg _ ≤ _ at hAvg
    linarith only [hAvg,hdef,(div_le_iff₀ hδ).mp hd₂]
  · linarith only [hCh,hlo,hd₁]
  · linarith only [hJ,hlo,hdc,hd₁,hs]
  · linarith only [hju,hs]
  · unfold Sample.payoff Sample.M
    linarith only [hT,hJ,hlo,hdc,hd₁,hs]

/-- If the scaled deficit is below α, one fixed absolute constant
determines the starting ratio at every positive regularization weight. -/
theorem ratio_uniform :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : List ℚ) (s : ℚ) (D : ℕ) (α t : ℝ),
      let L := ((R.length:ℝ)+1)*D
      C ≤ L → α ≤ 1 → 0 < t →
      (2 - Slopes.Total.SD R s)*L < α →
      ∃ P : Sample, 0 < P.cost (letters R) D t ∧
        (L-C)*P.cost (letters R) D t ≤ (α+C*t)*P.payoff s := by
  obtain ⟨B,hB,loc⟩ := data_uniform
  refine ⟨B+2,by linarith only [hB],?_⟩
  intro R s D α t L hL ha ht hbad
  have hl : 0 < L := by linarith only [hB,hL]
  obtain ⟨P,d,hd,havg,hcharge,hlo,hhi,hout⟩ := loc R s L α hl ha hbad
  have hbd := mul_le_mul_of_nonneg_right hL hd.le
  have hj : 0 < P.joint := by linarith only [hlo,hbd,mul_pos hl hd,hd]
  have hnorm : P.cost (letters R) D t =
      P.avg (letters R) + t*(P.C+P.R 2) + (t/L)*P.joint := by
    unfold Sample.cost L
    rw [Nat.cast_add,Nat.cast_one]
  have hp : 0 < P.cost (letters R) D t := by
    rw [hnorm]
    exact add_pos_of_nonneg_of_pos (add_nonneg (P.avg_nonneg _)
      (mul_nonneg ht.le (add_nonneg P.C_nonneg (P.R_nonneg (by decide)))))
      (mul_pos (div_pos ht hl) hj)
  have hs : (t/L)*P.joint ≤ t*(2*d) := by
    refine (mul_le_mul_of_nonneg_left hhi (div_pos ht hl).le).trans_eq ?_
    rw [show 2*(L*d) = L*(2*d) by ring,← mul_assoc,div_mul_cancel₀ _ hl.ne']
  have hcost : P.cost (letters R) D t ≤ (α+(B+2)*t)*d := by
    rw [hnorm]
    linarith only [havg,hs,mul_le_mul_of_nonneg_left hcharge ht.le]
  have hc := pos_of_mul_pos_left (hp.trans_le hcost) hd.le
  have hp' : (L-(B+2))*d ≤ P.payoff s := by linarith only [hout,hd]
  refine ⟨P,hp,?_⟩
  linarith only [mul_le_mul_of_nonneg_left hp' hc.le,
    mul_le_mul_of_nonneg_left hcost (sub_nonneg.mpr hL)]

end Projections.Many.Start
