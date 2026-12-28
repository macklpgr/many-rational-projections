/- Adapted from Astra, sum-difference-rational-complexity, Apache-2.0.
   Modified for this project. Flexible alphabet and exact multiplicities
   for signed ordered monomials, including all positions of unit letters. -/
import Projections.JointBudget

namespace Projections.Joint
open SlopesFinite SlopesFinite.State SlopesFinite.Polynomial ReuseEntropy
  ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section
variable {G : Type} [AddCommGroup G] {k m d : ℕ}
attribute [local instance] State.finite

abbrev Letters (k m : ℕ) := Option (Fin m ⊕ Fin k)
def action (m : ℕ) (r : Fin k → G →+ G) : Letters k m → G →+ G
  | none => AddMonoidHom.id G
  | some (.inl _) => -(AddMonoidHom.id G)
  | some (.inr i) => -(r i)

def budget (m : ℕ) (Z : State G) (r : Fin k → G →+ G) :=
  (m:ℝ)*gain Z (AddMonoidHom.id G) + ∑ i, gain Z (r i)

theorem cost_le (m : ℕ) (Z : State G) (r : Fin k → G →+ G) :
    Φ (action m r) Z.bare-Z.H0 ≤ budget m Z r := by
  have h := total_except Z.bare (action m r) none rfl
  change Φ (action m r) Z.bare-Z.H0 ≤ _ at h
  refine h.trans_eq ?_
  rw [Fintype.sum_option]
  simp only [Option.some_ne_none,if_false]
  rw [Fintype.sum_sum_type]
  simp [action,bare_cost,budget,Fintype.card_fin,nsmul_eq_mul]

theorem action_comm (m : ℕ) (r : Fin k → G →+ G) (hc : ∀ i j x, r i (r j x) = r j (r i x)) :
    ∀ i j x, action m r i (action m r j x) = action m r j (action m r i x) := by
  rintro (_|i) (_|j) x
  · rfl
  · rfl
  · rfl
  · rcases i with i|i <;> rcases j with j|j <;> simp [action]; exact hc _ _ _

abbrev Code (k : ℕ) := List (Fin k) × Bool
def attachLetter (l : Letters k m) (v : Code k) : Code k :=
  match l with
  | none => v
  | some (.inl _) => (v.1,!v.2)
  | some (.inr i) => (i::v.1,!v.2)

def decode : (D : ℕ) → Word (Letters k m) D → Code k
  | 0, _ => ([],false)
  | d+1, w => attachLetter w.1 (decode d w.2)

def evaluate (r : Fin k → G →+ G) (v : Code k) := signed v.2 (lettersProduct r v.1)
theorem eval_attachLetter (r : Fin k → G →+ G) (l : Letters k m) (v : Code k) :
    evaluate r (attachLetter l v) = (action m r l).comp (evaluate r v) := by
  rcases v with ⟨v,b⟩
  rcases l with _|(_|_) <;> cases b <;> ext x <;>
    simp [evaluate,attachLetter,action,signed,lettersProduct]

theorem decode_spec (r : Fin k → G →+ G) (w : Word (Letters k m) d) :
    wordMap (action m r) d w = evaluate r (decode d w) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (action m r w.1).comp (wordMap (action m r) d w.2) = evaluate r (attachLetter w.1 (decode d w.2))
    rw [ih,eval_attachLetter]

def copies (m : ℕ) (d : ℕ) (v : Code k) :=
  ∑ w : Word (Letters k m) d, if decode d w = v then 1 else 0

def count (m : ℕ) : ℕ → ℕ → Bool → ℕ
  | 0, e, b => if e = 0 ∧ b = false then 1 else 0
  | d+1, 0, b => count m d 0 b + m * count m d 0 (!b)
  | d+1, e+1, b => count m d (e+1) b + m * count m d (e+1) (!b) + count m d e (!b)

theorem count_eq (m d : ℕ) (l : List (Fin k)) (b : Bool) :
    copies m d (l,b) = count m d l.length b := by
  induction d generalizing l b with
  | zero =>
    change (∑ _ : Fin 1, if (([],false) : Code k) = (l,b) then 1 else 0) = _
    cases l <;> cases b <;> simp [count]
  | succ d ih =>
    change (∑ w : Letters k m × Word (Letters k m) d,
      if attachLetter w.1 (decode d w.2) = (l,b) then 1 else 0) = _
    rw [Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_sum_type]
    have hn (w : Word (Letters k m) d) (i : Fin m) :
        attachLetter (some (.inl i)) (decode d w) = (l,b) ↔ decode d w = (l,!b) := by
      simp [attachLetter,Prod.ext_iff]
    simp_rw [hn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    cases l with
    | nil =>
      have hx (w : Word (Letters k m) d) (i : Fin k) :
          attachLetter (m:=m) (some (.inr i)) (decode d w) ≠ ([],b) := by simp [attachLetter]
      simp_rw [if_neg (hx _ _),Finset.sum_const_zero]
      change copies m d ([],b) + (m * copies m d ([],!b) + 0) = _
      rw [ih,ih,add_zero]
      rfl
    | cons j l =>
      have hx (w : Word (Letters k m) d) (i : Fin k) :
          attachLetter (m:=m) (some (.inr i)) (decode d w) = (j::l,b) ↔ i=j ∧ decode d w = (l,!b) := by
        simp [attachLetter,Prod.ext_iff,and_assoc]
      simp_rw [hx,ite_and]
      have hu (i : Fin k) :
          (∑ w : Word (Letters k m) d, if i=j then (if decode d w = (l,!b) then 1 else 0) else 0) =
          if i=j then copies m d (l,!b) else 0 := by
        by_cases h : i=j <;> simp [copies,h]
      simp_rw [hu]
      rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ j)]
      change copies m d (j::l,b) + (m * copies m d (j::l,!b) + copies m d (l,!b)) = _
      rw [ih,ih,ih,← add_assoc]
      rfl

end
end Projections.Joint
