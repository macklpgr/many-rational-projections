import Projections.WordGrowth
import Projections.WordRoot
import Projections.ManyExpand

/-! # Applying simultaneous roots to Li's rational evaluations -/
noncomputable section
namespace Projections.Many

/-- One lifting order works for all alphabets and all degrees. -/
def Lift (v C : ℕ) : Prop :=
  ∀ (P : Sample) {R : List ℚ} {s : ℚ} {D m : ℕ},
      0 < D → 0 < m → D ≤ v*m → Slopes.Ratio R s D →
    let a := 2*((2*(R.length+1))^D*C)
    P.payoff s ≤ P.C/2 + (v:ℝ)*(P.block (letters R) m (a*a^2) - P.B.h +
      (a:ℝ)*(P.g (a^2+1)-P.g (a^2)))

lemma lift_order (v : ℕ) (hv : 0 < v) : ∃ C : ℕ, 0 < C ∧ Lift v C := by
  obtain ⟨C,hC,h⟩ := WordRoot.roots v hv
  refine ⟨C,hC,?_⟩
  intro P R s D m hd hm hvm hr
  obtain ⟨p,q,hp,hq,hq',rfl⟩ := hr
  obtain ⟨a,f,hf,ha⟩ := expand_words hd hv hm hvm hp
  obtain ⟨b,g,hg,hb⟩ := expand_words hd hv hm hvm hq
  obtain ⟨H,hH,hE,hN,A,B,d,hd',hc,hA,hB,ra,rb⟩ :=
    h (word (m:=m) (letters R)) p q a b f g hf hg ha hb
  have he : d^v*p = d^v*q*(p/q) := by rw [mul_assoc,mul_div_cancel₀ _ hq']
  exact P.word_output (letters R) (mul_ne_zero (pow_ne_zero _ hd') hq')
    he hv A B hc hA hB ra rb

lemma lift_max (V : ℕ) : ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ v : ℕ, 0 < v → v ≤ V →
    ∃ C : ℕ, 0 < C ∧ C ≤ C₀ ∧ Lift v C := by
  induction V with
  | zero => exact ⟨1,by decide,by intros; omega⟩
  | succ V ih =>
    obtain ⟨C₀,hc,h⟩ := ih
    obtain ⟨C,hp,hl⟩ := lift_order (V+1) (Nat.succ_pos _)
    refine ⟨max C C₀,lt_of_lt_of_le hc (le_max_right _ _),?_⟩
    intro v hv hv'
    rcases hv'.eq_or_lt with rfl|hv'
    · exact ⟨_,hp,le_max_left _ _,hl⟩
    obtain ⟨d,hd,hb,hL⟩ := h v hv (Nat.le_of_lt_succ hv')
    exact ⟨_,hd,hb.trans (le_max_right _ _),hL⟩

end Projections.Many

