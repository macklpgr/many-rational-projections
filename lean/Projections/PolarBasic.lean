/- Entropy bounds and diminishing increments for two kinds of noise. -/
import Projections.PolarIso

namespace Projections.Polar
open SlopesFinite SlopesFinite.State ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section
attribute [local instance] State.finite

variable {G : Type} [AddCommGroup G]

theorem Relabel.entropy {A S X : Type} [Fintype A] {p : Law A} {s : A → S} (i : Relabel p s)
    (x y : A → X) (h : ∀ w, y (i.e w) = x w) : H p x s = H p y s := by
  rw [← H_transport i.e p p (fun w => (i.mass w).symm) y s]
  have hy : y ∘ i.e = x := funext h
  rw [hy]
  exact H_side p x _ _ (fun v w => (i.cells v w).symm)

theorem plus_ge (U V : State G) : U.h ≤ (plus U V).h :=
  added_ge_left _ _ U.value V.value U.side V.side

theorem reduce_gain (U V W : State G) :
    (plus (plus U V) W).h - (plus U V).h ≤ (plus U W).h - U.h :=
  diminishing U.law W.law V.law U.value W.value V.value U.side W.side V.side

theorem mixMono (U V : State G) :
    Monotone (fun p : ℕ × ℕ => (mixture U V p.1 p.2).h) := by
  rintro ⟨s,t⟩ ⟨a,b⟩ ⟨hs,ht⟩
  have h1 : Monotone (fun i => (mixture U V i t).h) :=
    monotone_nat_of_le_succ (fun i => (plus_ge _ _).trans_eq (h_Iso (mixSuccL U V i t)))
  have h2 : Monotone (fun j => (mixture U V a j).h) :=
    monotone_nat_of_le_succ (fun j => (plus_ge _ _).trans_eq (h_Iso (mixSuccR U V a j)))
  exact (h1 hs).trans (h2 ht)

theorem mixGain (U V W : State G) :
    Antitone (fun p : ℕ × ℕ => (plus (mixture U V p.1 p.2) W).h - (mixture U V p.1 p.2).h) := by
  rintro ⟨s,t⟩ ⟨a,b⟩ ⟨hs,ht⟩
  have h1 : Antitone (fun i => (plus (mixture U V i t) W).h - (mixture U V i t).h) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [← h_Iso (plusCongr (mixSuccL U V i t) (refl W)),← h_Iso (mixSuccL U V i t)]
    exact reduce_gain _ _ _
  have h2 : Antitone (fun j => (plus (mixture U V a j) W).h - (mixture U V a j).h) := by
    apply antitone_nat_of_succ_le
    intro j
    rw [← h_Iso (plusCongr (mixSuccR U V a j) (refl W)),← h_Iso (mixSuccR U V a j)]
    exact reduce_gain _ _ _
  exact (h2 ht).trans (h1 hs)

namespace Triple
variable (T : Triple)

theorem hX : H T.law T.X T.side = T.M := T.xy.entropy _ _ T.xyY
theorem hZ : H T.law T.Z T.side = T.M := T.yz.entropy _ _ T.yzY
theorem D_nonneg : 0 ≤ T.D := by
  have h := H_subadd T.law (conditioning _) T.X T.Y T.side
  rw [T.hX] at h
  change T.joint ≤ T.M + T.M at h
  unfold D
  linarith

theorem h_tag : T.tag.h = T.M - T.D := by
  have h := H_chain T.law T.X T.Y T.side
  rw [T.hX] at h
  change T.joint = T.M + T.tag.h at h
  unfold D
  linarith

theorem mix_base (s : ℕ) : T.mix s 0 = T.g s :=
  congrArg (· - T.M) (h_Iso (plusEmpty (copies T.base s) T.tag))

theorem mix_tag (t : ℕ) : T.mix 0 t = (copies T.tag t).h - T.M :=
  congrArg (· - T.M) (h_Iso (comp (plusComm _ _) (plusEmpty (copies T.tag t) T.base)))

theorem mix_ub (s t : ℕ) : T.mix s t ≤ T.g (s+t) := by
  unfold mix g
  rw [← h_Iso (copiesAdd T.base s t)]
  apply sub_le_sub_right
  apply Recover.cond_mono
  intro i j h
  apply Prod.ext
  · exact (Prod.mk.inj h).1
  · exact funext fun l => congrArg Prod.fst (congrFun (Prod.mk.inj h).2 l)

theorem mix_mono : Monotone (fun p : ℕ × ℕ => T.mix p.1 p.2) :=
  fun _ _ e => sub_le_sub_right (mixMono T.base T.tag e) _

theorem mix_lb (s t : ℕ) : T.g s ≤ T.mix s t := by
  rw [← T.mix_base]
  exact T.mix_mono (a:=(s,0)) (b:=(s,t)) ⟨le_rfl,Nat.zero_le _⟩

theorem mix_lb_tag (s t : ℕ) : T.mix 0 t ≤ T.mix s t :=
  T.mix_mono (a:=(0,t)) (b:=(s,t)) ⟨Nat.zero_le _,le_rfl⟩

theorem mix_anti₁ :
    Antitone (fun p : ℕ × ℕ => T.mix (p.1+1) p.2 - T.mix p.1 p.2) := by
  intro i j e
  dsimp only [mix]
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
    ← h_Iso (mixSuccL T.base T.tag _ _),← h_Iso (mixSuccL T.base T.tag _ _)]
  exact mixGain T.base T.tag T.base e

theorem mix_anti₂ :
    Antitone (fun p : ℕ × ℕ => T.mix p.1 (p.2+1) - T.mix p.1 p.2) := by
  intro i j e
  dsimp only [mix]
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
    ← h_Iso (mixSuccR T.base T.tag _ _),← h_Iso (mixSuccR T.base T.tag _ _)]
  exact mixGain T.base T.tag T.tag e

theorem g_one : T.g 1 = 0 := sub_eq_zero.mpr (h_Iso (copiesOne T.base)).symm

theorem g_mono : Monotone T.g := by
  intro i j h
  rw [← T.mix_base,← T.mix_base]
  exact T.mix_mono (a:=(i,0)) (b:=(j,0)) ⟨h,le_rfl⟩

theorem g_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ T.g n :=
  T.g_one.ge.trans (T.g_mono hn)

theorem g_bound {n : ℕ} (hn : 0 < n) : T.g n ≤ ((n:ℝ)-1)*T.g 2 := by
  induction n,hn using Nat.le_induction with
  | base => simp [T.g_one]
  | succ n hn ih =>
    have h : T.mix (n+1) 0 - T.mix n 0 ≤ T.mix 2 0 - T.mix 1 0 :=
      T.mix_anti₁ (a:=(1,0)) (b:=(n,0)) ⟨hn,le_rfl⟩
    simp only [T.mix_base,T.g_one] at h
    push_cast
    linarith

end Triple
end
end Projections.Polar
