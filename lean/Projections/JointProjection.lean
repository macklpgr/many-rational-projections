/- Adapted from Astra, sum-difference-rational-complexity, Apache-2.0.
   Modified for this project. Nonnegative laws, field specialisation and
   both projection exponents with the joint coefficient. -/
import Projections.Joint
import SlopesFullLawScope
import SlopesA3Closed

namespace Projections.Joint
open SlopesFinite SlopesFinite.Polynomial SlopesFinite.ZeroMass
  ReuseEntropy DotLean.SlopeA
open scoped BigOperators
noncomputable section
variable {A G F : Type} [Fintype A]

theorem theoremB_nonnegative [AddCommGroup G] {k d : ℕ}
    (q : A → ℝ) (nn : ∀ a,0≤q a) (norm : ∑ a,q a=1)
    (x y : A→G) (r : Fin k→G→+G) (P Q : MvPolynomial (Fin k) ℤ)
    (comm : ∀ i j g,r i (r j g)=r j (r i g)) (hk : 1 ≤ k) (hd : 0<d)
    (dp : P.totalDegree≤d) (dq : Q.totalDegree≤d)
    (cp : ∀ e∈P.support,(MvPolynomial.coeff e P).natAbs≤2^d)
    (cq : ∀ e∈Q.support,(MvPolynomial.coeff e Q).natAbs≤2^d)
    (N : ℝ) (hx : rawEntropy q x≤N) (hy : rawEntropy q y≤N)
    (hi : rawEntropy q (fun w=>x w+y w)≤N)
    (hr : ∀ i,rawEntropy q (fun w=>x w+r i (y w))≤N) :
    rawEntropy q (fun w=>polynomialMap r Q (x w)+polynomialMap r P (y w))≤
      (2-1/(5+24*((k:ℝ)+1)*(d:ℝ)))*N := by
  let p := trimmed q nn norm
  have eqn (z : A→G) : entropy p (z ∘ incl q)=rawEntropy q z := trimmed_entropy q nn norm z
  rw [←eqn]
  apply Projections.Joint.theoremB p (x ∘ incl q) (y ∘ incl q) r P Q comm hk hd dp dq cp cq N
  · exact (eqn x).le.trans hx
  · exact (eqn y).le.trans hy
  · exact (eqn (fun w=>x w+y w)).le.trans hi
  · intro i;exact (eqn (fun w=>x w+r i (y w))).le.trans (hr i)

variable [Field F] {k d : ℕ}

theorem A_left_of_rep (hk : 1 ≤ k) (R : Finset (Option F)) (hR : R.Nonempty) (r : Fin k → F)
    (h0 : some (0:F) ∈ R) (h1 : some (1:F) ∈ R) (hInf : none ∈ R)
    (hr : ∀ i, some (r i) ∈ R) (s : F) (hrep : RepresentsAt r s d) :
    1/(5+24*((k:ℝ)+1)*(d:ℝ)) ≤ 2-sInf (EntExponents R hR s) ∧
    1/(5+24*((k:ℝ)+1)*(d:ℝ)) ≤ 2-sInf (CardExponents R hR s) := by
  obtain ⟨hd,P,Q,hp,hq,hne,eq⟩ := hrep
  let coeff := 2-1/(5+24*((k:ℝ)+1)*(d:ℝ))
  have he : EntBound R hR s coeff := by
    intro Ω hf p xy
    let x w := (xy w).1
    let y w := (xy w).2
    let V a := entropy p (proj a ∘ xy)
    let N := R.sup' hR V
    have hX : entropy p x ≤ N := by
      simpa only [V,proj,Function.comp_def,x,N,zero_mul,add_zero] using Finset.le_sup' V h0
    have hY : entropy p y ≤ N := Finset.le_sup' V hInf
    have hXY : entropy p (fun w => x w+y w) ≤ N := by
      simpa only [V,proj,Function.comp_def,x,y,N,one_mul] using Finset.le_sup' V h1
    have hdir : ∀ i, entropy p (fun w => x w + r i*y w) ≤ N :=
      fun i => Finset.le_sup' V (hr i)
    refine (target_recode p r P Q s hne eq x y).le.trans ?_
    let a (i : Fin k) := AddMonoidHom.mulLeft (r i)
    have hc (i j : Fin k) (v : F) : a i (a j v) = a j (a i v) := by
      change r i*(r j*v)=r j*(r i*v)
      ring
    exact Projections.Joint.theoremB p x y a P Q hc hk hd hp.1 hq.1 hp.2 hq.2 N hX hY hXY hdir
  have hc := entropy_to_card R hR s _ he
  have eb : BddBelow (EntExponents R hR s) := ⟨0,fun c h => ent_exponent_nonneg R hR s c h⟩
  have cb : BddBelow (CardExponents R hR s) := ⟨0,fun c h => card_exponent_nonneg R hR s c h⟩
  have hE := csInf_le eb (show coeff ∈ EntExponents R hR s from he)
  have hC := csInf_le cb (show coeff ∈ CardExponents R hR s from hc)
  unfold coeff at hE hC
  constructor <;> linarith

end
end Projections.Joint
