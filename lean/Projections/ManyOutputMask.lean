import Projections.ManyOutputPool

/-! # Hiding repeated coefficients under independent noise -/

noncomputable section
namespace Projections.Many.Sample
open SlopesFinite SlopesFinite.State ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
open Polar
attribute [local instance] State.finite

variable (P : Sample)

abbrev twin := P.Ω × P.Ω
def twinLaw := prod P.law P.law
def twinSide := split P.side P.side
def term (a b : ℤ) (w : P.twin) := a • P.Y w.1 + b • P.Y w.2
def two (a b : ℤ) := obs P.twinLaw P.twinSide (P.term a b)

abbrev Sender := DrawMap P.twinLaw P.twinSide P.law P.side

def signed (a : ℤ) (u : P.Sender) : P.Sender :=
  if 0 ≤ a then u else u.relabel P.neg

theorem signed_total (a : ℤ) (u : P.Sender) (w : P.twin) :
    (∑ _ : Fin a.natAbs, P.Y ((P.signed a u).f w)) = a • P.Y (u.f w) := by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℤ,
    Int.natCast_natAbs]
  by_cases ha : 0 ≤ a
  · simp [signed,ha,abs_of_nonneg]
  · have hn : a < 0 := lt_of_not_ge ha
    rw [abs_of_neg hn,signed,if_neg ha]
    change (-a) • P.Y (P.neg.e (u.f w)) = _
    rw [P.negY,neg_smul,smul_neg,neg_neg]

private theorem draw_bound (u : P.Sender) (l : ℕ) :
    (plus (obs P.twinLaw P.twinSide (P.Y ∘ u.f)) (copies P.B l)).h ≤
      (copies P.B (l+1)).h := by
  let W := copies P.B l
  let idW : DrawMap W.law W.side W.law W.side := ⟨id,fun _ => rfl,fun _ _ h => h⟩
  exact ((u.both idW).bound (fun w => P.Y w.1 + W.value w.2)).trans_eq
    (h_Iso (comp (plusComm P.B W) (copiesSucc P.B l)))

private theorem zero_bound (l : ℕ) :
    (plus (obs P.twinLaw P.twinSide (fun _ => (0:P.V))) (copies P.B l)).h ≤
      (copies P.B (l+1)).h := by
  let W := copies P.B l
  change H (prod P.twinLaw W.law) (fun w => 0 + W.value w.2)
    (split P.twinSide W.side) ≤ _
  simp only [zero_add,H_right]
  exact (plus_ge W P.B).trans_eq (h_Iso (copiesSucc P.B l))

abbrev Slots (a b : ℤ) (N : ℕ) :=
  Fin a.natAbs ⊕ Fin b.natAbs ⊕ Fin (N-(a.natAbs+b.natAbs))

/-- Zero padding permits the same coarse sample size for every row. -/
theorem hide (a b : ℤ) (N l : ℕ) (hab : a.natAbs+b.natAbs ≤ N) :
    (plus (P.two a b) (copies P.B (N*l))).h ≤ (copies P.B (N*l)).h +
      (N:ℝ)*((copies P.B (l+1)).h-(copies P.B l).h) := by
  let i : P.Sender := DrawMap.left P.law P.side P.law P.side
  let j : P.Sender := DrawMap.right P.law P.side P.law P.side
  let f : Slots a b N → P.twin → P.V :=
    Sum.elim (fun _ => P.Y ∘ (P.signed a i).f)
      (Sum.elim (fun _ => P.Y ∘ (P.signed b j).f) (fun _ _ => 0))
  have hcard : Fintype.card (Slots a b N) = N := by simp [Slots]; omega
  have hsum : (fun w => ∑ d, f d w) = P.term a b := by
    funext w
    simp only [f,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
      Finset.sum_const_zero,add_zero,P.signed_total]
    rfl
  have h := pool P.twinLaw P.twinSide f (copies P.B l)
  rw [hcard,hsum,h_Iso (plusCongr (refl _) (copiesMul P.B N l)),h_Iso (copiesMul P.B N l)] at h
  apply h.trans
  apply add_le_add_right
  conv_rhs => rw [←hcard,←nsmul_eq_mul,←Finset.card_univ,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro d _
  apply sub_le_sub_right
  rcases d with _|(_|_)
  · exact P.draw_bound _ _
  · exact P.draw_bound _ _
  · exact P.zero_bound _

end Projections.Many.Sample
