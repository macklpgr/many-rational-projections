/- Adapted from Astra, sum-difference-rational-complexity, Apache-2.0.
   Modified for this project. Rectangular noise arrays, each row reusing
   either one of two distinguished inputs. -/
import Projections.JointNoise
namespace Projections.Joint
open SlopesFinite SlopesFinite.State SlopesFinite.Polynomial ReuseEntropy
  ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section
variable {A B S G ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι] {n : ℕ}
abbrev Sample (A ι : Type) (n : ℕ) := (A × A) × (ι → Fin n → A)
abbrev Label (ι : Type) (n : ℕ) := Bool ⊕ (ι × Fin n)
def law (p : Law A) (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :=
  prod (prod p p) (piLaw (fun _ : ι => Grid.rowLaw p n))
def side (s : A → S) : Sample A ι n → (S × S) × (ι → Fin n → S) :=
  split (split s s) (fun w i j => s (w i j))
def chooseInput (z : A → G) (b : Bool) (a : A × A) := if b then z a.2 else z a.1

def flatten : Sample A ι n ≃ (Label ι n → A) where
  toFun w := Sum.elim (fun b => if b then w.1.2 else w.1.1) (fun ij => w.2 ij.1 ij.2)
  invFun w := ((w (.inl false),w (.inl true)), fun i j => w (.inr (i,j)))
  left_inv := by intro w; rfl
  right_inv := by intro w; funext j; cases j with
                  | inl b => cases b <;> rfl
                  | inr ij => rfl

theorem flatten_weights (p : Law A) (w : Sample A ι n) :
    (law p ι n).wt w = (piLaw (fun _ : Label ι n => p)).wt (flatten w) := by
  change (p.wt w.1.1 * p.wt w.1.2) * (∏ i, ∏ j, p.wt (w.2 i j)) =
    ∏ l, p.wt (flatten w l)
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp [flatten,mul_comm]
  rfl

theorem H_flat (p : Law A) (X : (Label ι n → A) → B) (s : A → S) :
    H (law p ι n) (X ∘ flatten) (side s) =
      H (piLaw (fun _ : Label ι n => p)) X (fun w j => s (w j)) := by
  let t := fun (w : Label ι n → A) j => s (w j)
  rw [← H_transport flatten (law p ι n) _ (flatten_weights p) X t]
  apply H_side
  intro v w
  constructor
  · intro h
    funext j
    cases j with
    | inl b =>
      cases b with
      | false => exact congrArg (fun t => t.1.1) h
      | true => exact congrArg (fun t => t.1.2) h
    | inr ij => exact congrFun (congrFun (congrArg Prod.snd h) ij.1) ij.2
  · intro h
    apply Prod.ext
    · exact Prod.ext (congrFun h (.inl false)) (congrFun h (.inl true))
    · exact funext fun i => funext fun j => congrFun h (.inr (i,j))

variable {m : ℕ}
def rowPlus (i : ι) (b : Bool) (hm : m ≤ n) : Fin (m+1) ↪ Label ι n where
  toFun := Fin.cases (.inl b) (fun j => .inr (i,Fin.castLE hm j))
  inj' := by
    intro j k
    refine Fin.cases ?_ (fun u => ?_) j <;> refine Fin.cases ?_ (fun v => ?_) k <;> simp

variable [AddCommGroup G]
def block (z : A → G) (hm : m ≤ n) (w : Fin n → A) := ∑ j, z (w (Fin.castLE hm j))

theorem H_raw (p : Law A) (z : A → G) (s : A → S) (i : ι) (b : Bool) (hm : m ≤ n) :
    H (law p ι n) (fun w => chooseInput z b w.1 + block z hm (w.2 i)) (side s) =
    listEntropy p z s (fun _ : Fin (m+1) => AddMonoidHom.id G) := by
  let F := fun w : Fin (m+1) → A => ∑ j, z (w j)
  let obs := fun w : Label ι n → A => F (w ∘ rowPlus i b hm)
  have he : (fun w : Sample A ι n => chooseInput z b w.1 + block z hm (w.2 i)) =
      obs ∘ flatten := by
    funext w
    cases b <;> simp [rowPlus,obs,flatten,F,Fin.sum_univ_succ,chooseInput,block] <;> rfl
  rw [he,H_flat]
  exact H_restrict p (rowPlus i b hm) F (fun _ => s)

def takeRow (hm : m ≤ n) : Fin m ↪ Fin n where
  toFun := Fin.castLE hm
  inj' := by intro u v h; exact Fin.ext (congrArg (fun i : Fin n => i.val) h)

theorem H_block (p : Law A) (z : A → G) (s : A → S) (hm : m ≤ n) :
    H (Grid.rowLaw p n) (block z hm) (fun w j => s (w j)) =
    listEntropy p z s (fun _ : Fin m => AddMonoidHom.id G) :=
  H_restrict p (takeRow hm) (fun w => ∑ j, z (w j)) (fun _ => s)

def takeRows (w : ι → ℕ) (hw : ∀ i, w i ≤ n) : (Σ i, Fin (w i)) ↪ ι × Fin n where
  toFun t := (t.1,Fin.castLE (hw t.1) t.2)
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain rfl : i = j := (Prod.mk.inj h).1
    have he : x = y := (takeRow (hw i)).injective (Prod.mk.inj h).2
    rw [he]

theorem list_rows (p : Law A) (z : A → G) (s : A → S) (α : ι → G →+ G)
    (m : ι → ℕ) (hm : ∀ i, m i ≤ n) :
    H (piLaw (fun _ : ι => Grid.rowLaw p n)) (fun w => ∑ i, α i (block z (hm i) (w i)))
      (fun w i j => s (w i j)) =
      listEntropy p z s (fun ij : Σ i, Fin (m i) => α ij.1) := by
  let e := (Equiv.curry ι (Fin n) A).symm
  let P := piLaw (fun _ : ι => Grid.rowLaw p n)
  let Q := piLaw (fun _ : ι × Fin n => p)
  have hw (w : ι → Fin n → A) : P.wt w = Q.wt (e w) := by
    change (∏ i, ∏ j, p.wt (w i j)) = ∏ ij, p.wt (e w ij)
    rw [Fintype.prod_prod_type]
    rfl
  let F := fun w : (Σ i, Fin (m i)) → A => ∑ ij, α ij.1 (z (w ij))
  refine Eq.trans ?_ (H_restrict p (takeRows m hm) F (fun _ => s))
  rw [← H_transport e P Q hw]
  simp only [F,Function.comp_def,Fintype.sum_sigma,map_sum,block]
  apply H_side
  intro v w
  simp [funext_iff,e]

attribute [local instance] State.finite

theorem reuse (Y : State G) (m : ι → ℕ) (hm : ∀ i, 0 < m i) (α : ι → G →+ G)
    (b : ι → Bool) :
    H (prod Y.law Y.law) (fun w => ∑ i, α i (chooseInput Y.value (b i) w))
      (split Y.side Y.side) ≤
    listEntropy Y.law Y.value Y.side (fun ij : Σ i, Fin (m i) => α ij.1) +
      ∑ i, (h (iidPrefix Y (m i)) - h (iidPrefix Y (m i - 1))) := by
  let N := Finset.univ.sup m
  have hN (i : ι) : m i ≤ N := Finset.le_sup (f:=m) (Finset.mem_univ i)
  have hh := shared (prod Y.law Y.law) (Grid.rowLaw Y.law N)
    (fun i => chooseInput Y.value (b i)) (fun i => block Y.value (hN i))
    (split Y.side Y.side) (fun w j => Y.side (w j)) α
  rw [list_rows Y.law Y.value Y.side α m hN] at hh
  refine hh.trans (le_of_eq (congrArg (_ + ·) ?_))
  apply Finset.sum_congr rfl
  intro i _
  have hr := iidPrefix_list Y (m i-1)
  rw [Nat.sub_add_cancel (hm i)] at hr
  rw [hr,iidPrefix_list]
  exact congrArg₂ (· - ·) (H_raw Y.law Y.value Y.side i (b i) (hN i))
    (H_block Y.law Y.value Y.side (hN i))

end
end Projections.Joint
