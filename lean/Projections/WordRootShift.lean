import Projections.WordRootPower
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # Weighted shifts for a sum of products

Each term uses a separate cyclic coordinate. Shifts are twisted by
the sum of the preceding coordinates, evaluated at a primitive root. -/
open Finset
open scoped Fin.NatCast
noncomputable section

namespace Projections.WordRoot

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]
variable {v n m : ℕ} [NeZero v] {ζ : K}

abbrev States (I : Type) (v : ℕ) := I → Fin v

def stepAt (v : ℕ) [NeZero v] (a : I) : States I v := Pi.single a 1

def phase (idx : Fin n → I) (i : Fin n) (z : States I v) : Fin v :=
  ∑ j : Fin n with j < i, z (idx j)

def twist (ζ : K) (idx : Fin n → I) (f : Fin n → Fin v → K)
    (i : Fin n) (z : States I v) : K :=
  ζ ^ (phase idx i z).val * f i (z (idx i))

def shift (ζ : K) (idx : Fin n → I) (f : Fin n → Fin v → K) (i : Fin n) :
    Matrix (States I v) (States I v) K :=
  Matrix.of fun z w => if z + stepAt v (idx i) = w then twist ζ idx f i z else 0

private theorem shift_mul (ζ : K) (idx : Fin n → I) (f : Fin n → Fin v → K)
    (i : Fin n) (A : Matrix (States I v) (States I v) K) (z w : States I v) :
    (shift ζ idx f i * A) z w = twist ζ idx f i z * A (z+stepAt v (idx i)) w := by
  simp [Matrix.mul_apply,shift,ite_mul]

private theorem shift_power (ζ : K) (idx : Fin n → I) (f : Fin n → Fin v → K)
    (i : Fin n) (k : ℕ) (z w : States I v) :
    ((shift ζ idx f i)^k) z w =
      if z + k • stepAt v (idx i) = w then
        ∏ j ∈ range k, twist ζ idx f i (z + j • stepAt v (idx i))
      else 0 := by
  induction k generalizing z with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ',shift_mul,ih,prod_range_succ',mul_ite,mul_zero,succ_nsmul']
    simp only [succ_nsmul',add_assoc,zero_smul,add_zero]
    rw [mul_comm (twist _ _ _ _ z)]

omit [Fintype I] in
private theorem phase_skip (idx : Fin n → I) (i : Fin n) (p : I)
    (hp : ∀ j < i, idx j ≠ p) (k : ℕ) (z : States I v) :
    phase idx i (z+k • stepAt v p) = phase idx i z := by
  unfold phase
  apply sum_congr rfl
  intro j hj
  simp [stepAt,hp j (mem_filter.mp hj).2]

private theorem shift_cycle (hζ : IsPrimitiveRoot ζ v) (idx : Fin n → I)
    (hinj : Function.Injective idx) (f : Fin n → Fin v → K) (i : Fin n) :
    shift ζ idx f i ^ v = (∏ j, f i j) • (1 : Matrix (States I v) (States I v) K) := by
  have ha : v • stepAt v (idx i) = 0 := by
    funext a
    simp [stepAt,Pi.single_apply,nsmul_one]
  ext z w
  rw [shift_power,ha,add_zero,Matrix.smul_apply,Matrix.one_apply]
  split
  · rw [smul_eq_mul,mul_one,←Fin.prod_univ_eq_prod_range]
    have he (j : Fin v) :
        twist ζ idx f i (z + j.val • stepAt v (idx i)) =
        ζ^(phase idx i z).val * f i (z (idx i) + j) := by
      unfold twist
      rw [phase_skip idx i _ (fun a ha => fun e => ha.ne (hinj e))]
      simp [stepAt,nsmul_one,Fin.cast_val_eq_self]
    simp_rw [he]
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←pow_mul,
      Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow,one_mul]
    exact Fintype.prod_equiv (Equiv.addLeft (z (idx i))) _ (f i) (fun _ => rfl)
  · rw [smul_zero]

omit [Fintype I] in
private theorem twist_skip (ζ : K) (idx : Fin n → I) (f : Fin n → Fin v → K)
    (i : Fin n) (p : I) (hp : ∀ j ≤ i, idx j ≠ p) (z : States I v) :
    twist ζ idx f i (z+stepAt v p) = twist ζ idx f i z := by
  have h := phase_skip idx i p (fun j hj => hp j hj.le) 1 z
  rw [one_smul] at h
  unfold twist
  rw [h]
  simp [stepAt,hp _ le_rfl]

omit [Fintype I] in
private theorem twist_bump (hζ : IsPrimitiveRoot ζ v) (idx : Fin n → I)
    (hinj : Function.Injective idx) (f : Fin n → Fin v → K) {i j : Fin n}
    (h : i < j) (z : States I v) :
    twist ζ idx f j (z+stepAt v (idx i)) = ζ * twist ζ idx f j z := by
  have he : phase idx j (z+stepAt v (idx i)) = phase idx j z + 1 := by
    simp only [phase,stepAt,Pi.add_apply,Pi.single_apply,hinj.eq_iff,sum_add_distrib]
    simp [h]
  have hp : ζ^(phase idx j z + 1).val = ζ * ζ^(phase idx j z).val := by
    rw [show phase idx j z + 1 = (((phase idx j z).val+1:ℕ) : Fin v) by
      rw [Nat.cast_add,Nat.cast_one,Fin.cast_val_eq_self]]
    rw [Fin.val_natCast,←pow_eq_pow_mod _ hζ.pow_eq_one,pow_succ']
  unfold twist
  rw [he,hp,mul_assoc]
  simp [stepAt,hinj.eq_iff,h.ne']

private theorem shift_twist (hζ : IsPrimitiveRoot ζ v) (idx : Fin n → I)
    (hinj : Function.Injective idx) (f : Fin n → Fin v → K) {i j : Fin n}
    (h : i < j) :
    shift ζ idx f i * shift ζ idx f j = ζ • (shift ζ idx f j * shift ζ idx f i) := by
  ext z w
  rw [shift_mul,Matrix.smul_apply,shift_mul]
  simp only [shift,Matrix.of_apply,add_right_comm z (stepAt v (idx j)) (stepAt v (idx i)),
    twist_bump hζ idx hinj f h,twist_skip ζ idx f i (idx j)
      (fun k hk e => (hk.trans_lt h).ne (hinj e)),smul_eq_mul]
  split <;> ring

private theorem shift_comm (ζ : K) (idx : Fin n → I) (idy : Fin m → I)
    (hd : ∀ i j, idx i ≠ idy j) (f : Fin n → Fin v → K) (g : Fin m → Fin v → K)
    (i : Fin n) (j : Fin m) :
    shift ζ idx f i * shift ζ idy g j = shift ζ idy g j * shift ζ idx f i := by
  ext z w
  rw [shift_mul,shift_mul]
  simp only [shift,Matrix.of_apply,add_right_comm z (stepAt v (idy j)) (stepAt v (idx i)),
    twist_skip ζ idy g j (idx i) (fun k _ => (hd _ _).symm),
    twist_skip ζ idx f i (idy j) (fun k _ => hd _ _)]
  split <;> ring

/-- One twisted shift per product in the sum. -/
def root (ζ : K) (idx : Fin n → I) (f : Fin n → Fin v → K) :=
  ∑ i, shift ζ idx f i

theorem root_pow [CharZero K] (hζ : IsPrimitiveRoot ζ v) (hv : 0 < v)
    (idx : Fin n → I) (hinj : Function.Injective idx) (f : Fin n → Fin v → K) :
    root ζ idx f ^ v = (∑ i, ∏ j, f i j) • (1 : Matrix (States I v) (States I v) K) := by
  unfold root
  suffices h : ∀ s : Finset (Fin n), (∑ i ∈ s, shift ζ idx f i)^v =
      (∑ i ∈ s, ∏ j, f i j) • (1 : Matrix (States I v) (States I v) K) from h univ
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp [zero_pow hv.ne']
  | insert i s h ih =>
    have hne : i ∉ s := fun hi => (h i hi).false
    have hc : (∑ j ∈ s, shift ζ idx f j)*shift ζ idx f i =
        ζ • (shift ζ idx f i * (∑ j ∈ s, shift ζ idx f j)) := by
      rw [sum_mul,mul_sum,smul_sum]
      exact sum_congr rfl (fun j hj => shift_twist hζ idx hinj f (h j hj))
    rw [sum_insert hne,sum_insert hne,add_comm,twisted_pow hζ hv hc,ih,
      shift_cycle hζ idx hinj f i,add_smul,add_comm]

theorem root_comm (ζ : K) (idx : Fin n → I) (idy : Fin m → I)
    (hd : ∀ i j, idx i ≠ idy j) (f : Fin n → Fin v → K) (g : Fin m → Fin v → K) :
    Commute (root ζ idx f) (root ζ idy g) := by
  unfold root Commute SemiconjBy
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_mul]
  exact sum_congr rfl (fun j _ => shift_comm ζ idx idy hd f g i j)

end Projections.WordRoot
