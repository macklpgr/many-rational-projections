import Projections.WordLaw
import Projections.LocalEntropy

/-! Choose a uniform mark and an independent sign. The sign is retained as a
label so every signed projection has the entropy of the original projection. -/

noncomputable section
namespace Projections.Many.Start
open Finset Real SlopesFinite ReuseEntropy DotComb.GridEntropy Polar
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [Module ℚ G]
variable {F : Finset (G × G)} [Nonempty ↥F] {S : Finset G}

def flip (F : Finset (G × G)) [Nonempty ↥F] :
    Relabel (uniformLaw (Bool × ↥F)) Prod.fst where
  e := Equiv.prodCongr (Equiv.swap true false) (Equiv.refl _)
  mass _ := rfl
  cells _ _ := (Equiv.swap true false).injective.eq_iff

def signed (b : Bool) (x : G) : G := if b then -x else x

omit [Module ℚ G] in
lemma signed_eq {b c : Bool} (h : b = c) (x y : G) : signed b x = signed c y ↔ x = y := by
  subst c
  cases b <;> simp [signed]

def marks (F : Finset (G × G)) [Nonempty ↥F] : Sample where
  V := G
  add := inferInstance
  moduleQ := inferInstance
  Ω := Bool × ↥F
  finite := inferInstance
  S := Bool
  law := uniformLaw _
  side := Prod.fst
  X w := signed w.1 w.2.val.1
  Y w := signed w.1 w.2.val.2
  neg := flip F
  negX w := by
    rcases w with ⟨b,x⟩
    cases b
    · rfl
    · exact (neg_neg _).symm
  negY w := by
    rcases w with ⟨b,x⟩
    cases b
    · rfl
    · exact (neg_neg _).symm

omit [Nonempty ↥F] in
lemma signed_output (r : ℚ) (w : Bool × ↥F) :
    (1:ℚ) • signed w.1 w.2.val.1 + r • signed w.1 w.2.val.2 =
    signed w.1 (w.2.val.1+r • w.2.val.2) := by
  rcases w with ⟨b,p⟩
  cases b <;> simp [signed,add_comm]

lemma joint_exact : (marks F).joint = log F.card := by
  let q := fun w : Bool × ↥F => (signed w.1 w.2.val.1,signed w.1 w.2.val.2)
  have h (v w : Bool × ↥F) (hs : v.1 = w.1) : q v = q w ↔ v.2 = w.2 := by
    unfold q
    rw [Prod.mk.injEq,signed_eq hs,signed_eq hs,Subtype.ext_iff,Prod.ext_iff]
  change H (uniformLaw _) q Prod.fst = _
  apply le_antisymm
  · rw [H_recode _ q Prod.snd Prod.fst h]
    simpa only [card_univ,Fintype.card_coe] using
      Local.entropy_le (uniformLaw (Bool × ↥F)) Prod.snd Prod.fst univ (fun _ => mem_univ _)
  · have hi : Function.Injective (pair Prod.fst q) := by
      intro v w e
      obtain ⟨hs,hq⟩ := Prod.mk.inj e
      exact Prod.ext hs ((h v w hs).mp hq)
    have hd := Local.decoded _ _ hi
    rw [Local.log_prod,Fintype.card_coe] at hd
    exact le_of_add_le_add_left hd

lemma out_entropy (r : ℚ) :
    (marks F).target r 1 = H (uniformLaw (Bool × ↥F))
      (fun w => w.2.val.1+r • w.2.val.2) Prod.fst := by
  refine H_recode _ (fun w : Bool × ↥F =>
    (1:ℚ) • signed w.1 w.2.val.1 + r • signed w.1 w.2.val.2) _ Prod.fst ?_
  intro v w e
  rw [signed_output,signed_output,signed_eq e]

lemma out_lower {r : ℚ} (hi : Set.InjOn (fun p : G × G => p.1 + r • p.2) ↑F) :
    log F.card ≤ (marks F).target r 1 := by
  rw [out_entropy]
  have h : Function.Injective (pair Prod.fst
      (fun w : Bool × ↥F => w.2.val.1+r • w.2.val.2)) := by
    intro v w e
    obtain ⟨hs,hq⟩ := Prod.mk.inj e
    exact Prod.ext hs (Subtype.ext (hi v.2.property w.2.property hq))
  have hd := Local.decoded _ _ h
  rw [Local.log_prod,Fintype.card_coe] at hd
  exact le_of_add_le_add_left hd

lemma out_upper {r : ℚ} (h : ∀ p ∈ F, p.1 + r • p.2 ∈ S) :
    (marks F).target r 1 ≤ log S.card := by
  rw [out_entropy]
  exact Local.entropy_le _ _ _ _ fun w => h _ w.2.property

lemma y_upper (h : ∀ p ∈ F, p.2 ∈ S) : (marks F).B.h ≤ log S.card := by
  refine (H_recode (uniformLaw (Bool × ↥F)) (fun w => signed w.1 w.2.val.2)
    (fun w => w.2.val.2) Prod.fst (fun _ _ e => signed_eq e _ _)).le.trans ?_
  exact Local.entropy_le _ _ _ _ fun w => h _ w.2.property

lemma avg_upper (R : List ℚ)
    (h : ∀ p ∈ F, p.2 ∈ S ∧ p.1+p.2 ∈ S ∧ ∀ i, p.1 + R.get i • p.2 ∈ S) :
    (marks F).avg (letters R) ≤ 2*log S.card - log F.card := by
  have ha := y_upper (S:=S) (F:=F) (fun p hp => (h p hp).1)
  have hb (i : Fin (R.length+1)) : (marks F).target (letters R i) 1 ≤ log S.card := by
    refine out_upper ?_
    intro p hp
    cases i using Fin.cases with
    | zero => simpa only [letters,Fin.cons_zero,one_smul] using (h p hp).2.1
    | succ i => exact (h p hp).2.2 i
  have hf (i : Fin (R.length+1)) :
      (marks F).D (letters R i) ≤ 2*log S.card - log F.card := by
    unfold Sample.D
    rw [joint_exact]
    linarith only [ha,hb i]
  unfold Sample.avg
  apply (div_le_iff₀ (by positivity)).mpr
  refine (sum_le_sum (fun i _ => hf i)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

end Projections.Many.Start
