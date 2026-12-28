import Projections.LocalBounds

/-! Localization of three-projection witnesses. The cover S may include colors
that are not used. Its size controls every marginal, and both signs of its
pairwise sumsets are small. No torsion hypothesis is required. -/

namespace Projections.Local
open Finset Real
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

universe u

theorem localize_uniform (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [AddCommGroup G] [DecidableEq G] (d : ℝ) (N : ℕ) (E : Finset (G × G)),
      C ≤ d → 0 < N → E.Nonempty → (colors E).card ≤ 3*N →
      2 * Real.log N - Real.log E.card ≤ d →
      ∃ (F : Finset (G × G)) (S : Finset G),
        F ⊆ E ∧ F.Nonempty ∧ colors F ⊆ S ∧ S.card ≤ 3*N ∧
        2 * Real.log S.card - Real.log F.card ≤
          (2 * Real.log N - Real.log E.card) + ε*d ∧
        2 * Real.log N - C*d ≤ Real.log F.card ∧
        Real.log (S + S).card ≤ Real.log N + C*d ∧
        Real.log (S - S).card ≤ Real.log N + C*d := by
  obtain ⟨B,hB,h⟩ := localized_bound.{u} ε he
  let C := 65536 + B + 128/ε
  have hq : 0 < 128/ε := by positivity
  have hc : 65536 + B < C := by unfold C; linarith only [hq]
  refine ⟨C,by linarith only [hB,hc],?_⟩
  intro G _ _ d N E hd hN hE hu hdef
  have hd' : 65536 ≤ d := by linarith only [hc,hB,hd]
  have hd0 : 0 < d := by linarith only [hd']
  have hε : 128 ≤ ε*d := by
    rw [mul_comm, ← div_le_iff₀ he]
    unfold C at hd
    linarith only [hB,hd]
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h3 := log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
  have h3' := log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
  let p := exp (-d) / 18
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 := by
    unfold p
    linarith only [exp_le_one_iff.mpr (neg_nonpos.mpr hd0.le)]
  have hlp : -2*d ≤ log p := by
    unfold p
    rw [log_div (by positivity) (by norm_num),log_exp]
    linarith only [hd',log_le_sub_one_of_pos (show (0:ℝ) < 18 by norm_num)]
  have hm : 2*p*(3*(N:ℝ))^2 ≤ sz E := by
    have ha := exp_le_exp.mpr
      (show -d + log ((N:ℝ)^2) ≤ log (sz E) by
        rw [log_pow]
        norm_num only [Nat.cast_ofNat]
        change 2 * log (N:ℝ) - log (sz E) ≤ d at hdef
        linarith only [hdef])
    rw [exp_add, exp_log (by positivity), exp_log (sz_pos.mpr hE)] at ha
    unfold p
    linarith only [ha]
  have hld : 2*log (3*(N:ℝ)) - log (sz E) ≤ 2*d := by
    rw [log_mul (by norm_num) hN'.ne']
    change 2 * log (N:ℝ) - log (sz E) ≤ d at hdef
    linarith only [hd',hdef,h3]
  have hu' : sz (colors E) ≤ 3*(N:ℝ) := by unfold sz; exact_mod_cast hu
  obtain ⟨S,hs,hf,hcst,hlo,hplus,hminus⟩ :=
    h G E (3*N) p d (by positivity) hu' hp hp' hlp hd' hε hm hld
  rw [log_mul (by norm_num) hN'.ne'] at hcst hlo hplus hminus
  have hBd := mul_le_mul_of_nonneg_right hc.le hd0.le
  have hBd' := mul_nonneg hB.le hd0.le
  refine ⟨inside E S,S,inside_sub _ _,hf,inside_colors _ _,(card_le_card hs).trans hu,
    ?_,?_,?_,?_⟩
  · unfold sz at hcst
    linarith only [hcst,h3,hε]
  · unfold sz at hlo
    linarith only [hlo,h3',hBd,hBd',hd0]
  · unfold sz at hplus
    linarith only [hplus,hBd,h3,hd']
  · unfold sz at hminus
    linarith only [hminus,hBd,h3,hd']

theorem localize (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℝ) (N : ℕ) (E : Finset (G × G)),
      C ≤ d → 0 < N → E.Nonempty → (colors E).card ≤ 3*N →
      2 * Real.log N - Real.log E.card ≤ d →
      ∃ (F : Finset (G × G)) (S : Finset G),
        F ⊆ E ∧ F.Nonempty ∧ colors F ⊆ S ∧ S.card ≤ 3*N ∧
        2 * Real.log S.card - Real.log F.card ≤
          (2 * Real.log N - Real.log E.card) + ε*d ∧
        2 * Real.log N - C*d ≤ Real.log F.card ∧
        Real.log (S + S).card ≤ Real.log N + C*d ∧
        Real.log (S - S).card ≤ Real.log N + C*d := by
  obtain ⟨C,hc,h⟩ := localize_uniform ε he
  exact ⟨C,hc,h G⟩

end Projections.Local
