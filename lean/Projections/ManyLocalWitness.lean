import Projections.ManyLocal
import Projections.ManyLocalPower

/-! Localized witnesses for Li's normalized sum-difference exponents. -/

namespace Projections.ManyLocal
open Finset Real
open scoped Pointwise

/-- At an arbitrary lower cutoff M, localize any strict exponent violation.
The tolerance and the exponent slack are on the scale d = log N / L.
The cost coefficient is independent of R, s, L, r and M. -/
theorem witness (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : List ℚ) (s : ℚ) (L r M : ℝ),
      0 < L → r ≤ 1 → (2 - Slopes.Total.SD R s)*L < r →
      ∃ (t : ℕ) (d : ℝ) (F : Finset ((Fin t → ℚ) × (Fin t → ℚ))) (S : Finset (Fin t → ℚ)),
        M ≤ d ∧ 1 ≤ d ∧ F.Nonempty ∧
        (∀ p ∈ F, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1+p.2 ∈ S ∧ ∀ i, p.1 + R.get i • p.2 ∈ S) ∧
        Set.InjOn (fun p : (Fin t → ℚ) × (Fin t → ℚ) => p.1 + s • p.2) ↑F ∧
        Real.log S.card ≤ L*d + C*d ∧
        2*Real.log S.card - Real.log F.card ≤ (r+ε)*d ∧
        2*(L*d) - C*d ≤ Real.log F.card ∧
        Real.log (S+S).card ≤ L*d + C*d ∧
        Real.log (S-S).card ≤ L*d + C*d := by
  obtain ⟨C,hC,loc⟩ := localize_uniform.{0} ε he
  refine ⟨C+1,by positivity,?_⟩
  intro R s L r M hL hr hbad
  let K := (R.length:ℝ)+3
  obtain ⟨t,N,d,E,hd,hN,hE,cap,hinj,hscale,hdef⟩ :=
    power R s L r (max (C*(1+log K)) (max M (max 1 (log K)))) hL hbad
  obtain ⟨hc,hd⟩ := max_le_iff.mp hd
  obtain ⟨hm,hd⟩ := max_le_iff.mp hd
  obtain ⟨h1,hK⟩ := max_le_iff.mp hd
  have hd0 := zero_le_one.trans h1
  have hr' (i : Fin R.length) :
      (E.image (fun p => p.1 + R.get i • p.2)).card ≤ N :=
    cap.size (some (R.get i)) (by simp [dirs])
  obtain ⟨F,S,hf,hF,hS,hcard,hcost,hlo,hplus,hminus⟩ :=
    loc R.length R.get (Fin t → ℚ) d N E hc hN hE cap.x cap.y cap.sum hr'
      (hdef.trans (mul_le_of_le_one_left hd0 hr))
  refine ⟨t,d,F,S,hm,h1,hF,hS,hinj.mono (coe_subset.mpr hf),?_,?_,?_,?_,?_⟩
  · have hp : 0 < (S.card:ℝ) := by
      obtain ⟨p,hp⟩ := hF
      exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨_,(hS p hp).1⟩)
    have hn : 0 < (N:ℝ) := by exact_mod_cast hN
    have hu : (S.card:ℝ) ≤ K*N := by unfold K; exact_mod_cast hcard
    have hlog := log_le_log hp hu
    rw [log_mul (by unfold K; positivity) hn.ne'] at hlog
    linarith only [hlog,hscale,hK,mul_nonneg hC.le hd0]
  · linarith only [hcost,hdef]
  · linarith only [hlo,hscale,hd0]
  · linarith only [hplus,hscale,hd0]
  · linarith only [hminus,hscale,hd0]

end Projections.ManyLocal
