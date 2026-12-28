import Projections.Bezout
import Projections.Exact
import Projections.Grid

/-! # Specialization and the sharp projective examples -/
open Slopes Slopes.Strips Slopes.Total Slopes.Projections
noncomputable section
namespace Projections.Frame

variable {k D : ℕ}

/-- Use t = C L and M = L ^ S. The one common integer C clears
the polynomial Bézout identity for every specialization. -/
theorem large_examples (hk : 0 < k) (hd : 0 < D) :
    ∃ C L₀ : ℕ, 0 < C ∧ 0 < L₀ ∧ ∀ L ≥ L₀,
      Instance k D (slopes k (C*L)) (target k D (C*L)) ∧
      2*(S k D:ℝ)*Real.log L ≤ SD (slopes k (C*L)) (target k D (C*L)) *
        (Real.log (8*C:ℕ) + ((S k D:ℝ)+1)*Real.log L) := by
  obtain ⟨C,hc,h⟩ := bezout hk hd
  obtain ⟨t₀,he⟩ := exact_family (C := C) hk hd
  refine ⟨C,k+3+t₀,hc,by omega,?_⟩
  intro L hl
  have hL : 0 < L := by omega
  have hcl := Nat.le_mul_of_pos_left L hc
  have ht : k+3 ≤ C*L := by omega
  have hw := h _ ht
  refine ⟨he (C*L) (by omega) hw,?_⟩
  have hm : C * L ^ S k D ≤ (C*L) ^ S k D := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by unfold S; omega) C)
  obtain ⟨E,hE,hout,hin⟩ := grid ht (pow_pos hL _) hm hw (Z_pos ht)
  have hineq := (admissible_SD (slopes k (C*L)) (target k D (C*L))).2 E _ hE (by exact Nat.succ_le_of_lt (by positivity)) hin
  rw [hout,show 8*(C*L)*L^S k D = (8*C)*L^(S k D+1) by ring,
      Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,Nat.cast_mul (8*C),
      Real.log_mul (by positivity) (by positivity),Nat.cast_pow,Real.log_pow] at hineq
  push_cast at hineq ⊢
  simpa only [mul_assoc] using hineq

/-- The configuration can depend on the tolerance. -/
theorem projective_examples (hk : 0 < k) (hd : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, Instance k D (slopes k t) (target k D t) ∧
      2 - SD (slopes k t) (target k D t) < 1/(((k:ℝ)+1)*D+2) + ε := by
  obtain ⟨C,L₀,hc,h₀,h⟩ := large_examples hk hd
  let B := 2 * Real.log (8*C:ℕ)
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (B/ε))
  let L := m + L₀
  have hl : L₀ ≤ L := Nat.le_add_left ..
  have hp : 0 < L := h₀.trans_le hl
  have ha : B/ε < Real.log L := by
    apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
    exact hm.trans_le (Nat.cast_le.mpr (Nat.le_add_right ..))
  have hB := (div_lt_iff₀ hε).mp ha
  obtain ⟨hi,hs⟩ := h L hl
  refine ⟨C*L,hi,?_⟩
  let σ := SD (slopes k (C*L)) (target k D (C*L))
  have h₂ : σ ≤ 2 := SD_le (two _ _)
  have hb : σ * Real.log (8*C:ℕ) ≤ B :=
    mul_le_mul_of_nonneg_right h₂ (Real.log_natCast_nonneg _)
  have hlog := Real.log_natCast_nonneg L
  have hbig : 0 < Real.log L :=
    lt_of_not_ge (by intro hle; have he := le_antisymm hle hlog
                     rw [he,zero_mul] at hB
                     exact (not_lt_of_ge (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))) hB)
  have hq : 2 - σ < 2/((S k D:ℝ)+1) + ε := by
    rw [←sub_lt_iff_lt_add,lt_div_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_right _ hlog
    have hsmall : 0 ≤ (S k D:ℝ) * (Real.log L * ε) := by positivity
    change 2*(S k D:ℝ)*Real.log L ≤ σ * _ at hs
    nlinarith only [hs,hsmall,hb,hB]
  have eq : 2/((S k D:ℝ)+1) = 1/(((k:ℝ)+1)*D+2) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    unfold S
    push_cast
    ring
  rwa [eq] at hq

theorem uniform_upper (hk : 0 < k) (hd : 0 < D) :
    sInf (deficits k D) ≤ 1/(((k:ℝ)+1)*D+2) := by
  by_contra! he
  obtain ⟨t,hi,h⟩ := projective_examples hk hd (sub_pos.mpr he)
  rw [add_sub_cancel] at h
  exact (not_lt_of_ge (csInf_le ⟨0,deficit_nonneg k D⟩
    (show 2 - SD (slopes k t) (target k D t) ∈ deficits k D from ⟨_,_,hi,rfl⟩))) h

end Projections.Frame
