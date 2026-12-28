/- Information identities on independent blocks with separate side data. -/
import Projections.PolarBasic
namespace Projections.Polar
open SlopesFinite SlopesFinite.State ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section
attribute [local instance] State.finite
variable {A B C D X Y Z W G : Type} [Fintype A] [Fintype B]

theorem H_congr (p : Law A) (q : Law B) (e : A ≃ B)
    (x : A → X) (y : B → Y) (c : A → C) (d : B → D)
    (hw : ∀ w, p.wt w = q.wt (e w))
    (hs : ∀ v w, c v = c w ↔ d (e v) = d (e w))
    (hx : ∀ v w, c v = c w → (x v = x w ↔ y (e v) = y (e w))) :
    H p x c = H q y d := by
  rw [← H_transport e p q hw y d]
  exact (H_recode p x (y ∘ e) c hx).trans (H_side p (y ∘ e) c (d ∘ e) hs)

theorem I_formula (p : Law A) (x : A → X) (y : A → Y) (c : A → C) :
    I p x y c = H p x c + H p y c - H p (pair x y) c := by
  rw [H_chain]
  unfold I
  ring

theorem I_congr (p : Law A) (q : Law B) (e : A ≃ B)
    (x : A → X) (y : A → Y) (z : B → Z) (w : B → W) (c : A → C) (d : B → D)
    (hw : ∀ u, p.wt u = q.wt (e u))
    (hs : ∀ u v, c u = c v ↔ d (e u) = d (e v))
    (hx : ∀ u v, c u = c v → (x u = x v ↔ z (e u) = z (e v)))
    (hy : ∀ u v, c u = c v → (y u = y v ↔ w (e u) = w (e v))) :
    I p x y c = I q z w d := by
  rw [I_formula,I_formula q,H_congr p q e x z c d hw hs hx,H_congr p q e y w c d hw hs hy]
  congr 1
  exact H_congr p q e _ _ c d hw hs (by
    intro i j h
    simp only [pair,Prod.mk.injEq,hx i j h,hy i j h])

theorem I_nonneg (p : Law A) (x : A → X) (y : A → Y) (c : A → C) :
    0 ≤ I p x y c :=
  sub_nonneg.mpr (conditioning p y (pair c x) Prod.fst)

theorem I_split_le (p : Law A) (x : A → X) (y : A → Y) (z : A → Z) (c : A → C)
    (f : Y × Z → W) :
    I p x (f ∘ pair y z) c ≤ I p x y c + I p x z c + I p y z (pair c x) := by
  apply (dpi_of_conditioning p (conditioning p) x (pair y z) c f).trans
  rw [I_formula p y z]
  unfold I
  linarith only [H_subadd p (conditioning p) y z c]

variable [AddCommGroup G]
def cross (U V W : State G) : ℝ :=
  I (prod U.law (prod V.law W.law)) (fun w => U.value w.1 + V.value w.2.1)
    (fun w => U.value w.1 + W.value w.2.2) (split U.side (split V.side W.side))

theorem cross_comm (U V W : State G) : cross U V W = cross U W V := by
  unfold cross
  rw [I_symmetry]
  apply I_congr _ _ ((Equiv.refl U.Ω).prodCongr (Equiv.prodComm V.Ω W.Ω))
  · intro w
    change U.law.wt w.1 * (V.law.wt w.2.1 * W.law.wt w.2.2) =
      U.law.wt w.1 * (W.law.wt w.2.2 * V.law.wt w.2.1)
    rw [mul_comm (V.law.wt _)]
  · intro v w
    simp [split,and_comm]
  · exact fun _ _ _ => Iff.rfl
  · exact fun _ _ _ => Iff.rfl

theorem cross_noise (U V W N : State G) : cross U V (plus N W) ≤ cross U V W := by
  let q := prod U.law (prod V.law W.law)
  let x := fun w : U.Ω × V.Ω × W.Ω => U.value w.1 + V.value w.2.1
  let y := fun w : U.Ω × V.Ω × W.Ω => U.value w.1 + W.value w.2.2
  let c := split U.side (split V.side W.side)
  refine le_trans (le_of_eq ?_) (independent_addNoiseDPI q N.law x y N.value c N.side)
  let e : (U.Ω × V.Ω × N.Ω × W.Ω) ≃ (U.Ω × V.Ω × W.Ω) × N.Ω :=
    ⟨fun w => ((w.1,w.2.1,w.2.2.2),w.2.2.1),fun w => (w.1.1,w.1.2.1,w.2,w.1.2.2),
      fun _ => rfl,fun _ => rfl⟩
  unfold cross
  apply I_congr _ _ e
  · intro w
    change U.law.wt w.1 * (V.law.wt w.2.1 * (N.law.wt w.2.2.1 * W.law.wt w.2.2.2)) =
      U.law.wt w.1 * (V.law.wt w.2.1 * W.law.wt w.2.2.2) * N.law.wt w.2.2.1
    ring
  · intro v w
    simp [c,split,plus,State.sum,e,and_assoc,and_comm]
  · exact fun _ _ _ => Iff.rfl
  · intro v w _
    have he (t : U.Ω × V.Ω × N.Ω × W.Ω) :
        U.value t.1 + (plus N W).value t.2.2 = y (e t).1 + N.value (e t).2 := by
      change U.value t.1 + (N.value t.2.2.1 + W.value t.2.2.2) =
        U.value t.1 + W.value t.2.2.2 + N.value t.2.2.1
      abel
    rw [he,he]

theorem cross_reduce (U W N : State G) : cross U (plus N W) (plus N W) ≤ cross U W W := by
  apply (cross_noise _ _ _ _).trans
  rw [cross_comm]
  exact cross_noise _ _ _ _
end
end Projections.Polar
