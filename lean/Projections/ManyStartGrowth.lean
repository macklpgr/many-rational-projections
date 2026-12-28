import Projections.ManyStartLaw
import Projections.ManyLocalWitness

/-! Entropy of two signed coordinates. The three possible sumsets
are the same ones as in LocalTarget. -/

noncomputable section
namespace Projections.Many.Start
open Finset Real SlopesFinite ReuseEntropy DotComb.GridEntropy Polar
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [Module ℚ G]
variable {F : Finset (G × G)} [Nonempty ↥F] {S : Finset G}

open Local (sz sz_pos sz_union)
variable [DecidableEq G]

private def pool (S : Finset G) : Finset G := (S+S) ∪ (-(S+S)) ∪ (S-S)

omit [Module ℚ G] in
private lemma in_pool (b c : Bool) {x y : G} (hx : x ∈ S) (hy : y ∈ S) :
    signed b x + signed c y ∈ pool S := by
  have h := mem_add.mpr ⟨_,hx,_,hy,rfl⟩
  unfold signed
  split <;> split
  · rw [← neg_add]
    exact mem_union_left _ (mem_union_right _ (neg_mem_neg h))
  · rw [add_comm,← sub_eq_add_neg]
    exact mem_union_right _ (mem_sub.mpr ⟨_,hy,_,hx,rfl⟩)
  · rw [← sub_eq_add_neg]
    exact mem_union_right _ (mem_sub.mpr ⟨_,hx,_,hy,rfl⟩)
  · exact mem_union_left _ (mem_union_left _ h)

omit [Module ℚ G] in
private lemma pool_size (hs : S.Nonempty) {k : ℝ} (hp : log (S+S).card ≤ k)
    (hm : log (S-S).card ≤ k) : log (pool S).card ≤ k+2 := by
  have hp' : sz (S+S) ≤ exp k := (log_le_iff_le_exp (sz_pos.mpr (hs.add hs))).mp hp
  have hm' : sz (S-S) ≤ exp k := (log_le_iff_le_exp (sz_pos.mpr (hs.sub hs))).mp hm
  have ht : 0 < sz (pool S) := sz_pos.mpr
    ((hs.sub hs).mono (show S-S ⊆ pool S from subset_union_right))
  have hb : sz (pool S) ≤ 3 * exp k := by
    have h1 := sz_union ((S+S) ∪ (-(S+S))) (S-S)
    have h2 := sz_union (S+S) (-(S+S))
    rw [show sz (-(S+S)) = sz (S+S) by rw [sz,sz,card_neg]] at h2
    unfold pool
    linarith only [hp',hm',h1,h2]
  have hlog := log_le_log ht hb
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hlog
  change log (sz (pool S)) ≤ k+2
  linarith only [hlog,log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]

omit [Module ℚ G] [DecidableEq G] in
private lemma twice (U : State G) : (copies U 2).h = (plus U U).h := by
  rw [← State.h_Iso (copiesSucc U 1),← State.h_Iso (plusCongr (copiesOne U) (refl U))]

attribute [local instance] State.finite

lemma charge (h : ∀ p ∈ F, p.1 ∈ S ∧ p.2 ∈ S) {k : ℝ}
    (hp : log (S+S).card ≤ k) (hm : log (S-S).card ≤ k) :
    (marks F).C + (marks F).R 2 ≤ 4*(k+2)-2*log F.card := by
  have hn : S.Nonempty := by
    obtain ⟨p⟩ := (inferInstance : Nonempty ↥F)
    exact ⟨_,(h _ p.property).1⟩
  have hs := pool_size hn hp hm
  let P := marks F
  have hxy : (plus P.A P.B).h ≤ k+2 := by
    refine (Local.entropy_le _ _ _ (pool S) ?_).trans hs
    intro w
    exact in_pool w.1.1 w.2.1 (h _ w.1.2.property).1 (h _ w.2.2.property).2
  have hxx : (plus P.A P.A).h ≤ k+2 := by
    refine (Local.entropy_le _ _ _ (pool S) ?_).trans hs
    intro w
    exact in_pool w.1.1 w.2.1 (h _ w.1.2.property).1 (h _ w.2.2.property).1
  have hyy : (plus P.B P.B).h ≤ k+2 := by
    refine (Local.entropy_le _ _ _ (pool S) ?_).trans hs
    intro w
    exact in_pool w.1.1 w.2.1 (h _ w.1.2.property).2 (h _ w.2.2.property).2
  unfold Sample.R Sample.C
  rw [twice,twice,joint_exact]
  linarith only [hxy,hxx,hyy]

theorem data (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : List ℚ) (s : ℚ) (L r : ℝ),
      0 < L → r ≤ 1 → (2 - Slopes.Total.SD R s)*L < r →
      ∃ (P : Sample) (d : ℝ), 0 < d ∧
        P.avg (letters R) ≤ (r+ε)*d ∧ P.C + P.R 2 ≤ C*d ∧
        2*(L*d) - C*d ≤ P.joint ∧ P.joint ≤ 2*(L*d) + C*d ∧
        L*d - C*d ≤ P.payoff s := by
  obtain ⟨C,hc,loc⟩ := ManyLocal.witness ε he
  refine ⟨6*C+8,by positivity,?_⟩
  intro R s L r hL hr hbad
  obtain ⟨t,d,F,S,hd,hd1,hF,hS,hi,hs,hdef,hlo,hp,hm⟩ := loc R s L r 0 hL hr hbad
  let : Nonempty ↥F := hF.to_subtype
  let P := marks F
  have hJ : P.joint = log F.card := joint_exact
  have hAvg : P.avg (letters R) ≤ 2*log S.card - log F.card :=
    avg_upper R fun p hp => (hS p hp).2
  have hC : P.C + P.R 2 ≤ 4*(L*d+C*d+2)-2*log F.card :=
    charge (fun p h => ⟨(hS p h).1,(hS p h).2.1⟩) hp hm
  have hT : log F.card ≤ P.target s 1 := out_lower hi
  have hcd := mul_nonneg hc.le hd
  refine ⟨P,d,zero_lt_one.trans_le hd1,hAvg.trans hdef,?_,?_,?_,?_⟩
  · linarith only [hC,hlo,hd1]
  · linarith only [hJ,hlo,hcd,hd]
  · linarith only [hAvg,P.avg_nonneg (letters R),hs,hJ,hcd,hd]
  · unfold Sample.payoff Sample.M
    linarith only [hT,hJ,hlo,hcd,hd]

end Projections.Many.Start
