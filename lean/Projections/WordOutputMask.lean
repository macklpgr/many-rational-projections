import Projections.WordLaw
import Projections.PolarRepeated

/-! # A word-weighted bound for repeated coordinates

Every signed occurrence has its own independent noise block. Repetitions
of coordinates and words are allowed. The map into the full word array
records the occurrence as part of the repetition index.
-/

noncomputable section
namespace Projections.WordOutput
open SlopesFinite SlopesFinite.State ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
open Polar Many
attribute [local instance] State.finite

variable {k m l : ℕ} {A S ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
variable (P : Sample)

def scalar (a : ℚ) : P.V →+ P.V where
  toFun x := a • x
  map_zero' := smul_zero _
  map_add' x y := smul_add _ x y

private theorem embed_noise (r : Fin k → ℚ) (w : ι → Fin m → Fin k) (l : ℕ) :
    (tensor (fun i => scalar P (word r (w i))) (copies P.B l)).h ≤
      P.block r m (Fintype.card ι*l) := by
  let e₀ : (ι × Fin l) ≃ Fin (Fintype.card ι*l) := Fintype.equivFinOfCardEq (by simp)
  let e : (ι × Fin l) ↪ (Fin m → Fin k) × Fin (Fintype.card ι*l) :=
    ⟨fun i => (w i.1,e₀ i),fun _ _ h => e₀.injective (congrArg Prod.snd h)⟩
  let b := fun i : (Fin m → Fin k) × Fin (Fintype.card ι*l) => scalar P (word r i.1)
  have h := listEntropy_mono_embedding P.law P.Y P.side b e
  let a := fun _ : Fin l => AddMonoidHom.id P.V
  exact (h_Iso (flattenTensor P.B (fun i => scalar P (word r (w i))) a)).trans_le h

private theorem one_draw (p : Law A) (s : A → S) (u : DrawMap p s P.law P.side)
    (i : ι) (l : ℕ) :
    let W := copies P.B l
    H (prod p (piLaw (fun _ : ι => W.law)))
        (fun t => P.Y (u.f t.1) + W.value (t.2 i))
        (split s (fun t j => W.side (t j))) ≤ (copies P.B (l+1)).h := by
  let W := copies P.B l
  let hmap := u.both (DrawMap.coordinate W.law W.side i)
  exact (hmap.bound (fun t => P.Y t.1 + W.value t.2)).trans_eq
    (h_Iso (comp (plusComm P.B W) (copiesSucc P.B l)))

private theorem signed_draw (p : Law A) (s : A → S) (u : DrawMap p s P.law P.side)
    (i : ι) (l : ℕ) (ε : ℚ) (he : ε = 0 ∨ ε = 1 ∨ ε = -1) :
    let W := copies P.B l
    H (prod p (piLaw (fun _ : ι => W.law)))
        (fun t => ε • P.Y (u.f t.1) + W.value (t.2 i))
        (split s (fun t j => W.side (t j))) ≤ (copies P.B (l+1)).h := by
  let W := copies P.B l
  rcases he with rfl | rfl | rfl
  · simp only [zero_smul,zero_add]
    let hmap := (DrawMap.right p s (piLaw (fun _ : ι => W.law))
      (fun t j => W.side (t j))).thenMap (DrawMap.coordinate W.law W.side i)
    exact (hmap.bound W.value).trans ((plus_ge W P.B).trans_eq (h_Iso (copiesSucc P.B l)))
  · simp only [one_smul]
    exact one_draw P p s u i l
  · have h := one_draw P p s (u.relabel P.neg) i l
    simpa only [DrawMap.relabel,Function.comp_apply,P.negY,neg_smul,one_smul] using h

/-- A shared input with arbitrarily dependent draws and arbitrary word
multipliers, including repetitions, costs at most one complete block
plus one marginal increment per slot. -/
theorem mask (r : Fin k → ℚ) (w : ι → Fin m → Fin k) (l : ℕ)
    (p : Law A) (s : A → S) (u : ι → DrawMap p s P.law P.side)
    (ε : ι → ℚ) (he : ∀ i, ε i = 0 ∨ ε i = 1 ∨ ε i = -1) :
    H p (fun t => ∑ i, word r (w i) • (ε i • P.Y ((u i).f t))) s ≤
    P.block r m (Fintype.card ι*l) +
      (Fintype.card ι:ℝ)*(P.g (l+1) - P.g l) := by
  let W := copies P.B l
  let f := fun i t => ε i • P.Y ((u i).f t)
  let α := fun i => scalar P (word r (w i))
  have h := Joint.shared p W.law f (fun _ => W.value) s W.side α
  apply h.trans
  apply add_le_add (embed_noise P r w l)
  rw [←nsmul_eq_mul,←Finset.card_univ,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  have hi := signed_draw P p s (u i) i l (ε i) (he i)
  have h₁ : (copies P.A l).h ≤ (copies P.A (l+1)).h := iid_mono P.A (Nat.le_succ l)
  apply (sub_le_sub_right hi W.h).trans
  unfold Sample.g
  unfold W
  linarith only [h₁]

end Projections.WordOutput
