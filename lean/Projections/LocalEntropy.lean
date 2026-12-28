import Projections.PolarBasic
import SlopesGridEntropy

/-! Conditional entropy tools for the localization proof. A decoder can use a
second independent, uniform reference mark, charging the sizes of two
difference sets instead of estimating changes of marginal laws. -/

namespace Projections.Local
open Finset Real SlopesFinite ReuseEntropy ReuseEntropy.IndependentBlocks DotComb.GridEntropy
noncomputable section

variable {A B S X Y Z : Type} [Fintype A] [Fintype B]

/-- A uniform code alphabet bounds conditional entropy from above. -/
theorem entropy_le (p : Law A) (x : A → X) (s : A → S) (T : Finset X)
    (h : ∀ a, x a ∈ T) : H p x s ≤ log T.card := by
  classical
  have hne : Nonempty A := by
    by_contra! he
    have ht := p.total
    simp at ht
  have hs : support x ⊆ T := by
    intro y hy
    obtain ⟨a,rfl⟩ := (mem_support x _).mp hy
    exact h a
  have hn : (support x).Nonempty :=
    ⟨_,(mem_support x _).mpr ⟨Classical.choice hne,rfl⟩⟩
  have hp : (0:ℝ) < (support x).card := Nat.cast_pos.mpr (card_pos.mpr hn)
  exact (Recover.cond_mono p x s (fun _ => ()) (fun _ _ _ => rfl)).trans
    ((entropy_support p x).trans (log_le_log hp (Nat.cast_le.mpr (card_le_card hs))))

/-- A uniform atom recoverable from the observation and side information
has at most the sum of their entropies in the chain rule. -/
theorem decoded [Nonempty A] [Fintype S] (s : A → S) (x : A → X)
    (h : Function.Injective (pair s x)) :
    log (Fintype.card A) ≤ log (Fintype.card S) + H (uniformLaw A) x s := by
  have hc := H_chain (uniformLaw A) s x (fun _ => ())
  have hs := H_side (uniformLaw A) x (pair (fun _ => ()) s) s
    (by intro i j; simp [pair])
  rw [hs] at hc
  have hb := entropy_le (uniformLaw A) s (fun _ => ()) univ (fun _ => mem_univ _)
  rw [card_univ] at hb
  rw [← uniform_injective (pair s x) h]
  exact hc.le.trans (add_le_add_left hb _)

private lemma uniform_prod [Nonempty A] [Nonempty B] :
    uniformLaw (A × B) = prod (uniformLaw A) (uniformLaw B) := by
  unfold prod uniformLaw
  rw [Law.mk.injEq]
  funext
  simp [Fintype.card_prod,mul_comm]

lemma log_prod [Nonempty A] [Nonempty B] :
    log (Fintype.card (A × B)) = log (Fintype.card A) + log (Fintype.card B) := by
  rw [Fintype.card_prod,Nat.cast_mul,log_mul (by positivity) (by positivity)]

/-- Charge two symbols from T and U and one observation independent of
the second mark. Only injectivity of the complete description is required. -/
theorem reference [Nonempty A] [Nonempty B] [Fintype S] (s : A → S) (x : A → X)
    (y : A × B → Y) (z : A × B → Z) (T : Finset Y) (U : Finset Z)
    (hy : ∀ w, y w ∈ T) (hz : ∀ w, z w ∈ U)
    (hd : ∀ v w : A × B, s v.1 = s w.1 → x v.1 = x w.1 →
      y v = y w → z v = z w → v = w) :
    log (Fintype.card A) + log (Fintype.card B) ≤ log (Fintype.card S) +
      (H (uniformLaw A) x s + (log T.card + log U.card)) := by
  let r := fun w : A × B => s w.1
  let q := fun w : A × B => x w.1
  let p := uniformLaw (A × B)
  have hi : Function.Injective (pair r (pair q (pair y z))) := by
    intro v w he
    simp only [pair, Prod.mk.injEq] at he
    exact hd v w he.1 he.2.1 he.2.2.1 he.2.2.2
  have h1 := decoded r (pair q (pair y z)) hi
  rw [log_prod] at h1
  have h2 := H_subadd p (conditioning p) q (pair y z) r
  have h3 := H_subadd p (conditioning p) y z r
  have h4 : H p q r = H (uniformLaw A) x s := by
    unfold p
    rw [uniform_prod]
    refine (H_side _ _ _ (split s (fun _ : B => ())) ?_).trans (H_left _ _ x s _)
    intro i j
    simp [split,r]
  exact h1.trans (add_le_add_right (h2.trans (add_le_add h4.le
    (h3.trans (add_le_add (entropy_le _ _ _ T hy) (entropy_le _ _ _ U hz))))) _)

end
end Projections.Local
