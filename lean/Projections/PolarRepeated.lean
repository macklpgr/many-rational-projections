/- A finite list of arbitrary functions of one source, with a common
   labeled marginal. All terms may be dependent, including repetitions. -/
import Projections.PolarBasic
namespace Projections.Polar
open SlopesFinite SlopesFinite.State ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section
attribute [local instance] State.finite
variable {A B C S L M G ι : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
  [DecidableEq ι] {p : Law A} {q : Law B} {r : Law C} {s : A → S} {l : B → L} {m : C → M}

/-- A sampling map preserves the law and computes the output labels from
    the source labels. The source can have additional information. -/
structure DrawMap (p : Law A) (s : A → S) (q : Law B) (l : B → L) where
  f : A → B
  same : SameLaw p q f id
  side : ∀ a b, s a = s b → l (f a) = l (f b)

namespace DrawMap

def left (p : Law A) (s : A → S) (q : Law B) (l : B → L) :
    DrawMap (prod p q) (split s l) p s where
  f := Prod.fst
  same := Polynomial.marginalL p q id
  side _ _ h := congrArg Prod.fst h

def right (p : Law A) (s : A → S) (q : Law B) (l : B → L) :
    DrawMap (prod p q) (split s l) q l where
  f := Prod.snd
  same := sameLaw_right p q id
  side _ _ h := congrArg Prod.snd h

def thenMap (u : DrawMap p s q l) (v : DrawMap q l r m) : DrawMap p s r m where
  f := v.f ∘ u.f
  same y := (sameLaw_comp p q u.f id u.same v.f y).trans (v.same y)
  side i j h := v.side _ _ (u.side i j h)

def relabel (u : DrawMap p s q l) (e : Relabel q l) : DrawMap p s q l where
  f := e.e ∘ u.f
  same y := by
    refine (sameLaw_comp p q u.f id u.same e.e y).trans ?_
    exact fiber_transport e.e q q (fun w => (e.mass w).symm) id y
  side i j h := (e.cells _ _).mpr (u.side i j h)

def coordinate (q : Law B) (l : B → L) (i : ι) :
    DrawMap (piLaw (fun _ : ι => q)) (fun w j => l (w j)) q l where
  f w := w i
  same := by
    classical
    intro v
    simpa [fiber] using expect_coordinate (fun _ : ι => q) i (fun w => if w = v then 1 else 0)
  side _ _ h := congrFun h i

def both {D K : Type} [Fintype D] {t : Law D} {k : D → K}
    (u : DrawMap p s q l) (v : DrawMap r m t k) :
    DrawMap (prod p r) (split s m) (prod q t) (split l k) where
  f := split u.f v.f
  same := by
    rintro ⟨y,z⟩
    change fiber _ _ _ = fiber _ (split id id) (y,z)
    rw [fiber_split,fiber_split,u.same y,v.same z]
  side i j h := Prod.ext (u.side _ _ (congrArg Prod.fst h)) (v.side _ _ (congrArg Prod.snd h))

theorem bound (u : DrawMap p s q l) (x : B → G) :
    H p (x ∘ u.f) s ≤ H q x l := by
  apply (Recover.cond_mono p (x ∘ u.f) s (l ∘ u.f) u.side).trans
  rw [Recover.H_cond_chain,Recover.H_cond_chain]
  exact le_of_eq (congrArg₂ (· - ·)
    (entropy_eq_of_sameLaw _ _ _ _ (sameLaw_comp p q u.f id u.same (pair l x)))
    (entropy_eq_of_sameLaw _ _ _ _ (sameLaw_comp p q u.f id u.same l)))

end DrawMap

variable [AddCommGroup G]

theorem noiseSum (U : State G) (n : ℕ) :
    H (piLaw (fun _ : ι => (copies U n).law))
      (fun w => ∑ i, (copies U n).value (w i)) (fun w i => (copies U n).side (w i)) =
    (copies U (Fintype.card ι*n)).h := by
  have e := Fintype.equivFin ι
  have hi := relabelTensor (copies U n)
    (fun _ : Fin (Fintype.card ι) => AddMonoidHom.id G) e
  exact (h_Iso hi).trans (h_Iso (copiesMul U _ _))

theorem repeated (U : State G) (n : ℕ) (p : Law A) (s : A → S)
    (f : ι → DrawMap p s U.law U.side) :
    H p (fun a => ∑ i, U.value ((f i).f a)) s ≤
      (copies U (Fintype.card ι*n)).h +
      (Fintype.card ι:ℝ)*((copies U (n+1)).h-(copies U n).h) := by
  let W := copies U n
  have h := Joint.shared p W.law (fun i => U.value ∘ (f i).f) (fun _ => W.value)
    s W.side (fun _ => AddMonoidHom.id G)
  apply h.trans
  apply add_le_add (noiseSum U n).le
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  apply sub_le_sub_right
  let hmap := (f i).both (DrawMap.coordinate W.law W.side i)
  have hh := hmap.bound (fun w => U.value w.1 + W.value w.2)
  exact hh.trans_eq (h_Iso (comp (plusComm U W) (copiesSucc U n)))

end
end Projections.Polar
