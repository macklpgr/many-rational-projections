import Projections.WordRootDefs
import Projections.WordRootShift
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp

/-! # Restricting the weighted shifts to rational matrices

Only the finitely many powers of a single root of unity contribute
denominators. Clear them once, uniformly over all input families. -/
open Finset
noncomputable section
namespace Projections.WordRoot

private theorem units (z : ℤ) {N : ℕ} (hz : z.natAbs ≤ N) :
    ∃ e : Fin N → ℚ, (∀ i, e i = 0 ∨ e i = 1 ∨ e i = -1) ∧
      (z:ℚ) = ∑ i, e i := by
  let s : ℚ := if 0 ≤ z then 1 else -1
  refine ⟨fun i => if i.val < z.natAbs then s else 0,?_,?_⟩
  · intro i
    unfold s
    by_cases h : i.val < z.natAbs <;> by_cases k : 0 ≤ z <;> simp [h,k]
  · rw [Fin.sum_univ_eq_sum_range (fun i => if i < z.natAbs then s else 0),←sum_filter]
    have h : (range N).filter (fun i => i < z.natAbs) = range z.natAbs := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [h,sum_const,card_range,nsmul_eq_mul]
    unfold s
    split
    · next h =>
      rw [mul_one,←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h]
    · next h =>
      rw [mul_neg_one,←Int.cast_natCast,Int.natCast_natAbs,abs_of_neg (by omega),Int.cast_neg,
        neg_neg]

private theorem clear {ι : Type} [Fintype ι] (g : ι → ℚ) :
    ∃ (d : ℚ) (N : ℕ), d ≠ 0 ∧ 0 < N ∧
      ∀ x, ∃ e : Fin N → ℚ, (∀ i, e i = 0 ∨ e i = 1 ∨ e i = -1) ∧
        d * g x = ∑ i, e i := by
  classical
  let D := ∏ x, (g x).den
  have hp : 0 < D := prod_pos (fun x _ => Rat.den_pos _)
  have hi (x : ι) : ∃ z : ℤ, (D:ℚ)*g x = z := by
    obtain ⟨u,hu⟩ := dvd_prod_of_mem (f:=fun x => (g x).den) (mem_univ x)
    change D = _ at hu
    refine ⟨(u:ℤ)*(g x).num,?_⟩
    rw [hu]
    push_cast
    rw [←Rat.den_mul_eq_num]
    ring
  choose z hz using hi
  let N := univ.sup (fun x => (z x).natAbs)
  refine ⟨D,N+1,(Nat.cast_pos.mpr hp).ne',by omega,fun x => ?_⟩
  rw [hz]
  exact units (z x) (le_trans (le_sup (f:=fun x => (z x).natAbs) (mem_univ x))
    (Nat.le_succ _))

variable {K T : Type} [Field K] [Algebra ℚ K] [Fintype T] [DecidableEq T]

/-- Rational blocks representing the action of a coefficient. -/
def expand (ρ : K →ₐ[ℚ] Matrix T T ℚ) (H : Type) [Fintype H] [DecidableEq H] :
    Matrix H H K →ₐ[ℚ] Matrix (H × T) (H × T) ℚ :=
  (Matrix.compAlgEquiv H T ℚ ℚ).toAlgHom.comp ρ.mapMatrix

theorem expand_entry (ρ : K →ₐ[ℚ] Matrix T T ℚ) {H : Type} [Fintype H] [DecidableEq H]
    (A : Matrix H H K) (z w : H) (j k : T) :
    expand ρ H A (z,j) (w,k) = ρ (A z w) j k := rfl

theorem clear_entries (ρ : K →ₐ[ℚ] Matrix T T ℚ) (ζ : K) (v : ℕ) :
    ∃ (d : ℚ) (N : ℕ), d ≠ 0 ∧ 0 < N ∧
      ∃ e : Fin v → T → T → Fin N → ℚ,
        (∀ t j k l, e t j k l = 0 ∨ e t j k l = 1 ∨ e t j k l = -1) ∧
        ∀ t j k, d * ρ (ζ^t.val) j k = ∑ l, e t j k l := by
  obtain ⟨d,N,hd,hN,h⟩ := clear (fun x : Fin v × T × T => ρ (ζ^x.1.val) x.2.1 x.2.2)
  choose e he hf using h
  exact ⟨d,N,hd,hN,fun t j k => e (t,j,k),fun t j k => he (t,j,k),fun t j k => hf (t,j,k)⟩

theorem expand_scalar (ρ : K →ₐ[ℚ] Matrix T T ℚ) (H : Type) [Fintype H] [DecidableEq H]
    (q : ℚ) :
    expand ρ H ((algebraMap ℚ K q) • (1 : Matrix H H K)) =
      q • (1 : Matrix (H × T) (H × T) ℚ) := by
  have he : (algebraMap ℚ K q) • (1 : Matrix H H K) = q • (1 : Matrix H H K) := by
    ext i j
    rw [Matrix.smul_apply,Matrix.smul_apply,Algebra.smul_def q,smul_eq_mul]
  rw [he,map_smul,map_one]

private theorem row_equiv {W H Z : Type} [Fintype H] [DecidableEq H] [Fintype Z]
    {wt : W → ℚ} {A : Matrix H H ℚ} {n : ℕ} (hc : Fintype.card Z = n)
    (h : ∀ i, ∃ (w : Z → W) (j : Z → H) (e : Z → ℚ),
      (∀ t, e t = 0 ∨ e t = 1 ∨ e t = -1) ∧
      ∀ k, A i k = ∑ t, if j t = k then e t * wt (w t) else 0) :
    Row wt A n := by
  let φ := (Fintype.equivFinOfCardEq hc).symm
  intro i
  obtain ⟨w,j,e,he,hf⟩ := h i
  refine ⟨w ∘ φ,j ∘ φ,e ∘ φ,fun t => he _,?_⟩
  intro k
  rw [hf]
  exact (φ.sum_comp (fun t => if j t = k then e t * wt (w t) else 0)).symm

variable {I W : Type} [Fintype I] [DecidableEq I]
variable {v n N : ℕ} [NeZero v]

/-- The signs are placed in the distinguished factor of each product. -/
def letter (K : Type) [Field K] [Algebra ℚ K] (wt : W → ℚ)
    (a : Fin n → Fin v → W) (s : Fin n → ℚ) (i : Fin n) (j : Fin v) : K :=
  algebraMap ℚ K ((if j = 0 then s i else 1) * wt (a i j))

theorem letter_sum (K : Type) [Field K] [Algebra ℚ K] (wt : W → ℚ)
    (a : Fin n → Fin v → W) (s : Fin n → ℚ) :
    ∑ i, ∏ j, letter K wt a s i j =
      algebraMap ℚ K (∑ i, s i * ∏ j, wt (a i j)) := by
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  unfold letter
  rw [←map_prod,prod_mul_distrib,prod_ite_eq',if_pos (mem_univ _)]

private theorem sign_mul {q r : ℚ} (h : q = 0 ∨ q = 1 ∨ q = -1)
    (h' : r = 0 ∨ r = 1 ∨ r = -1) :
    q*r = 0 ∨ q*r = 1 ∨ q*r = -1 := by
  rcases h with rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl <;> simp

set_option maxHeartbeats 600000 in
theorem expand_row (ρ : K →ₐ[ℚ] Matrix T T ℚ) (ζ : K)
    (d : ℚ) (e : Fin v → T → T → Fin N → ℚ)
    (he : ∀ t j k l, e t j k l = 0 ∨ e t j k l = 1 ∨ e t j k l = -1)
    (hf : ∀ t j k, d * ρ (ζ^t.val) j k = ∑ l, e t j k l)
    (idx : Fin n → I) (wt : W → ℚ) (a : Fin n → Fin v → W) (s : Fin n → ℚ)
    (hs : ∀ i, s i = 0 ∨ s i = 1 ∨ s i = -1) :
    Row wt (d • expand ρ _ (root ζ idx (letter K wt a s))) (n*(Fintype.card T*N)) := by
  apply row_equiv (Z:=Fin n × T × Fin N) (by simp)
  rintro ⟨z,j⟩
  let J : Fin n → Fin v := fun i => z (idx i)
  let ε : Fin n → ℚ := fun i => if J i = 0 then s i else 1
  let Wt : Fin n → W := fun i => a i (J i)
  let sh := fun i => z + stepAt v (idx i)
  let h := fun i => phase idx i z
  refine ⟨fun x => Wt x.1,fun x => (sh x.1,x.2.1),
    fun x => (e (h x.1) j x.2.1 x.2.2)*ε x.1,?_,?_⟩
  · intro x
    apply sign_mul (he _ _ _ _)
    unfold ε
    split
    · exact hs _
    · simp
  · rintro ⟨w,k⟩
    rw [Matrix.smul_apply,expand_entry,root,Matrix.sum_apply,map_sum,Matrix.sum_apply,
      smul_eq_mul,mul_sum,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_prod_type]
    change d * ρ (if sh i = w then ζ^(h i).val * algebraMap ℚ K (ε i * wt (Wt i))
      else 0) j k = _
    by_cases ht : sh i = w
    · rw [if_pos ht,mul_comm (ζ^(h i).val),←Algebra.smul_def,map_smul,
        Matrix.smul_apply,smul_eq_mul]
      simp only [Prod.mk.injEq,ht,true_and,sum_ite_irrel,sum_const_zero,
        sum_ite_eq',mem_univ,if_true,←sum_mul,←hf]
      ring
    · simp [ht]

end Projections.WordRoot
