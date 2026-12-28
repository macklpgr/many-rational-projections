import Projections.ManyLocalReference

/-! Simultaneous localization for an arbitrary number of finite directions. -/

namespace Projections.ManyLocal
open Finset Real
open Projections.Local (sz sz_pos sz_inj sz_nonneg sz_mono sz_union sz_sdiff sz_fiber sum_const_sz popular)
open scoped Pointwise
noncomputable section

universe u

/-- The localization cost is uniform in the directions and their number.
The scale must absorb the logarithm of the number of directions. -/
theorem localize_uniform (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (r : Fin k → ℚ) (G : Type u)
      [AddCommGroup G] [Module ℚ G] [DecidableEq G] (d : ℝ) (N : ℕ) (E : Finset (G × G)),
      C * (1 + Real.log ((k:ℝ)+3)) ≤ d → 0 < N → E.Nonempty →
      (E.image Prod.fst).card ≤ N → (E.image Prod.snd).card ≤ N →
      (E.image (fun p => p.1 + p.2)).card ≤ N →
      (∀ i, (E.image (fun p => p.1 + r i • p.2)).card ≤ N) →
      2 * Real.log N - Real.log E.card ≤ d →
      ∃ (F : Finset (G × G)) (S : Finset G),
        F ⊆ E ∧ F.Nonempty ∧
        (∀ p ∈ F, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1+p.2 ∈ S ∧ ∀ i, p.1 + r i • p.2 ∈ S) ∧
        S.card ≤ (k+3)*N ∧
        2 * Real.log S.card - Real.log F.card ≤
          (2 * Real.log N - Real.log E.card) + ε*d ∧
        2 * Real.log N - C*d ≤ Real.log F.card ∧
        Real.log (S + S).card ≤ Real.log N + C*d ∧
        Real.log (S - S).card ≤ Real.log N + C*d := by
  obtain ⟨B₀,hB₀,loc⟩ := reference_uniform.{u}
  let B := 2*B₀+2
  have hB : 0 < B := by unfold B; positivity
  let t := ⌊4*B/ε⌋₊+1
  have ht : 4*B < (t:ℝ)*ε := by
    apply (div_lt_iff₀ he).mp
    rw [show t = _+1 from rfl,Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  have hbudget := hB.le.trans (budget_ge hB.le t B)
  let C := 1+B₀+12/ε+(B+6)+(4*budget B t B+3*B+1)
  have hε : 0 < 12/ε := by positivity
  have hC1 : 1 ≤ C := by unfold C; linarith only [hB₀,hB,hbudget,hε]
  have hC0 : B₀ ≤ C := by unfold C; linarith only [hB,hbudget,hε]
  have hCε : 12/ε ≤ C := by unfold C; linarith only [hB₀,hB,hbudget]
  have hCf : B+6 ≤ C := by unfold C; linarith only [hB₀,hB,hbudget,hε]
  have hCs : 4*budget B t B+3*B+1 ≤ C := by unfold C; linarith only [hB₀,hB,hε]
  have hc := zero_lt_one.trans_le hC1
  refine ⟨C,hc,?_⟩
  intro k r G _ _ _ d N E hd hN hE hx hy hz hr hdef
  let D := dirs r
  let K := (k:ℝ)+3
  let n := K*N
  let M := K^2
  change C*(1+log K) ≤ d at hd
  change 2*log N-log (sz E) ≤ d at hdef
  have hK : 1 ≤ K := by unfold K; linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hK' := zero_lt_one.trans_le hK
  have hL := log_nonneg hK
  have hdC : C ≤ d := (le_mul_of_one_le_right hc.le (le_add_of_nonneg_right hL)).trans hd
  have hdK : log K ≤ d := by
    linarith only [hd,hC1,mul_le_mul_of_nonneg_right hC1 hL]
  have hroom : 12*(1+log K) ≤ ε*d := by
    have ha := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hCε)
      (by positivity : 0 ≤ 1+log K)
    linarith only [ha,mul_le_mul_of_nonneg_left hd he.le]
  have he' : 12 ≤ ε*d := by linarith only [hroom,hL]
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hn : 0 < n := mul_pos hK' hN'
  have hn' : log n = log K + log N := log_mul hK'.ne' hN'.ne'
  have hcap : Cap D E N := cap_dirs r hx hy hz hr
  have hd' : sz D ≤ K := by unfold sz K D; exact_mod_cast dirs_card r
  have hcolors : (colors D E).card ≤ (k+3)*N :=
    hcap.all_card.trans (Nat.mul_le_mul_right _ (dirs_card r))
  have hu : sz (colors D E) ≤ n := by unfold sz n K; exact_mod_cast hcolors
  obtain ⟨U,hU,hmass,hact⟩ := active hn hu
  obtain ⟨F,R,h⟩ := loc G D E U N n d hcap hN hE hmass (hC0.trans hdC)
    (hC1.trans hdC) hdef (by linarith only [hn',hL]) (by linarith only [hn',hdK])
  change Reference E F U R n d B at h
  have s : Setup D E U N n M d := by
    refine ⟨hcap,hE,hN',le_mul_of_one_le_left hN'.le hK,(sz_mono hU).trans hu,
      (sz_off D).trans (pow_le_pow_left₀ (sz_nonneg D) hd' 2),one_le_pow₀ hK,?_,
      hC1.trans hdC,?_,hact⟩
    · unfold M
      rw [log_pow,Nat.cast_ofNat]
      linarith only [hdK]
    · linarith only [hn',hdK,hdef]
  obtain ⟨S,hs,hf,hcost,hlo,hplus,hminus⟩ := s.finish h he' t ht
  refine ⟨inside D E S,S,inside_subset ..,hf,all_colors r,
    (card_le_card (hs.trans hU)).trans hcolors,?_,?_,?_,?_⟩
  · unfold sz at hcost
    linarith only [hcost,hroom,hn',hL]
  · unfold sz at hlo
    linarith only [hlo,hn',hL,mul_le_mul_of_nonneg_right hCf (hc.le.trans hdC)]
  · unfold sz at hplus
    linarith only [hplus,hn',hdK,mul_le_mul_of_nonneg_right hCs (hc.le.trans hdC)]
  · unfold sz at hminus
    linarith only [hminus,hn',hdK,mul_le_mul_of_nonneg_right hCs (hc.le.trans hdC)]

end
end Projections.ManyLocal
