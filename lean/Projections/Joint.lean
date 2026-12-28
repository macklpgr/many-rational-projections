/- Adapted from Astra, sum-difference-rational-complexity, Apache-2.0.
   Modified for this project. Transfer the joint entropy estimate with
   coefficient 24 to arbitrary commuting additive endomorphisms. -/
import Projections.JointAffine
import Projections.JointParameters

namespace Projections.Joint
open SlopesFinite SlopesFinite.State SlopesFinite.Polynomial SlopesFinite.Clone
  SlopesFinite.Recover SlopesFinite.Cells ReuseEntropy ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section
variable {A G : Type} [Fintype A] [AddCommGroup G] {k d : ℕ}
attribute [local instance] State.finite

theorem coefficient (r : Fin k → G →+ G) (P Q : Poly k)
    (comm : ∀ i j g, r i (r j g) = r j (r i g)) (hk : 1 ≤ k) (hd : 0 < d)
    (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (cp : ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2^d)
    (cq : ∀ e ∈ Q.support, (MvPolynomial.coeff e Q).natAbs ≤ 2^d) :
    ∃ (m : ℕ) (M : ℝ), 0 < M ∧ M*((m:ℝ)+k) ≤ 8*((k:ℝ)+1)*d ∧
      ∀ Z : State G, pairGain Z r P Q ≤ M*budget m Z r := by
  by_cases h : d = 1
  · subst d
    refine ⟨k+2,4,by norm_num,?_,fun Z => affine Z r P Q dp dq cp cq⟩
    push_cast
    linarith
  obtain ⟨t⟩ := parameters hk (show 2 ≤ d by omega)
  exact ⟨t.m,t.M,t.hM,t.cost,fun Z => pair_bound Z r P Q comm dp dq cp cq t⟩

theorem avg_budget (m : ℕ) (p : Law A) (x y : A → G) (r : Fin k → G →+ G) (u : ℝ)
    (hid : avg p x (fun c => gain (cellState p x y c) (AddMonoidHom.id G)) ≤ u)
    (hr : ∀ i, avg p x (fun c => gain (cellState p x y c) (r i)) ≤ u) :
    avg p x (fun c => budget m (cellState p x y c) r) ≤ ((m:ℝ)+k)*u := by
  let Z := cellState p x y
  have eq : avg p x (fun c => budget m (Z c) r) =
      (m:ℝ)*avg p x (fun c => gain (Z c) (AddMonoidHom.id G)) +
      ∑ i, avg p x (fun c => gain (Z c) (r i)) := by
    unfold avg budget
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro c _
      ring
    · apply Finset.sum_comm
  rw [eq]
  have su := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hr i)
  have sc : (∑ _ : Fin k, u) = (k:ℝ)*u := by simp [Fintype.card_fin,nsmul_eq_mul]
  rw [sc] at su
  change avg p x (fun c => gain (Z c) _) ≤ u at hid
  change (∑ i, avg p x (fun c => gain (Z c) (r i))) ≤ _ at su
  nlinarith [mul_le_mul_of_nonneg_left hid (show 0 ≤ (m:ℝ) by positivity)]

set_option maxHeartbeats 1400000 in
theorem joint15 (p : Law A) (x y : A → G) (r : Fin k → G →+ G) (P Q : MvPolynomial (Fin k) ℤ)
    (comm : ∀ i j g, r i (r j g) = r j (r i g)) (hk : 1 ≤ k) (hd : 0 < d)
    (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (cp : ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2^d)
    (cq : ∀ e ∈ Q.support, (MvPolynomial.coeff e Q).natAbs ≤ 2^d)
    (N δ : ℝ) (hxy : 2*N-δ ≤ entropy p (pair x y))
    (hx : entropy p x ≤ N) (hy : entropy p y ≤ N)
    (hi : entropy p (fun w => x w+y w) ≤ N)
    (hr : ∀ i, entropy p (fun w => x w+r i (y w)) ≤ N) :
    H (Clone.law p x) (fun i => polynomialMap r Q (first x y i)-polynomialMap r P (second x y i))
      (observed x) - H p y x ≤ 24*((k:ℝ)+1)*d*δ := by
  let Z := cellState p x y
  let F := fun (a : G × G) => polynomialMap r Q a.1-polynomialMap r P a.2
  let t := fun c => entropy (prod (Z c).law (Z c).law) (F ∘ split (Z c).value (Z c).value) - (Z c).H0
  obtain ⟨m,M,hM,hcost,h⟩ := coefficient r P Q comm hk hd dp dq cp cq
  have hcell (c : support x) : t c ≤ M*budget m (Z c) r := h _
  have lim := avg_mono p x _ _ hcell
  have fac : avg p x (fun c => M*budget m (Z c) r) = M*avg p x (fun c => budget m (Z c) r) := by
    unfold avg
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [fac] at lim
  have gid := eq14 p x y (AddMonoidHom.id G) N δ hxy hx hy hi hi
  rw [← avg_gain] at gid
  have gr (i : Fin k) := eq14 p x y (r i) N δ hxy hx hy hi (hr i)
  have e := avg_budget m p x y r (3*δ) gid (fun i => (avg_gain p x y (r i)).le.trans (gr i))
  have key : H (Clone.law p x) (fun i => polynomialMap r Q (first x y i)-polynomialMap r P (second x y i))
      (observed x) - H p y x = avg p x t := by
    rw [cond_pair,conditional_entropy,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    exact (mul_sub _ _ _).symm
  have hd0 : 0 ≤ δ := by
    have hu : entropy p (pair x y) ≤ entropy p x + entropy p y := H_subadd p (conditioning p) x y _
    linarith
  rw [key]
  calc
    _ ≤ M*avg p x (fun c => budget m (Z c) r) := lim
    _ ≤ M*(((m:ℝ)+k)*(3*δ)) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = M*((m:ℝ)+k)*(3*δ) := by ring
    _ ≤ 8*((k:ℝ)+1)*d*(3*δ) := mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1800000 in
theorem theoremB (p : Law A) (x y : A → G) (r : Fin k → G →+ G) (P Q : MvPolynomial (Fin k) ℤ)
    (comm : ∀ i j g, r i (r j g) = r j (r i g)) (hk : 1 ≤ k) (hd : 0 < d)
    (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (cp : ∀ e ∈ P.support, (MvPolynomial.coeff e P).natAbs ≤ 2^d)
    (cq : ∀ e ∈ Q.support, (MvPolynomial.coeff e Q).natAbs ≤ 2^d)
    (N : ℝ) (hx : entropy p x ≤ N) (hy : entropy p y ≤ N)
    (hi : entropy p (fun w => x w+y w) ≤ N)
    (hr : ∀ i, entropy p (fun w => x w+r i (y w)) ≤ N) :
    entropy p (fun w => polynomialMap r Q (x w)+polynomialMap r P (y w)) ≤
      (2-1/(5+24*((k:ℝ)+1)*d))*N := by
  let a := polynomialMap r P
  let b := polynomialMap r Q
  let T := entropy p (fun w => b (x w)+a (y w))
  let δ := 2*N-T
  let c := 24*((k:ℝ)+1)*d
  have t : T = 2*N-δ := by dsimp [δ];ring
  have hxy : 2*N-δ ≤ entropy p (pair x y) := by
    rw [← t]
    exact obs_mono p (pair x y) (fun w => b (x w)+a (y w)) (fun _ => ())
      (by intro i j _ e; exact congrArg (fun w : G×G => b w.1+a w.2) e)
  let q := Clone.law p x
  let X := observed x
  let Y := second x y
  let V := first x y
  have hj : 2*N-δ ≤ entropy q (pair X Y) :=
    hxy.trans_eq (observed_second p x y Prod.mk).symm
  have hhx : entropy q X ≤ N := (observed_first p x y (fun a _ => a)).le.trans hx
  have hhy : entropy q Y ≤ N := (observed_second p x y (fun _ b => b)).le.trans hy
  have hhv : entropy q V ≤ N := (entropy_first p x y).le.trans hy
  have h0 : entropy q (fun i => X i+Y i) ≤ N := (observed_second p x y (·+·)).le.trans hi
  have h1 : entropy q (fun i => X i+V i) ≤ N := (observed_first p x y (·+·)).le.trans hi
  have h2 : entropy q (fun i => b (X i)+a (Y i)) = 2*N-δ :=
    (observed_second p x y (fun u v => b u+a v)).trans t
  have he : H q Y X = H p y x := second_pairH p x y
  have indep : H q V (pair X Y) = H q Y X := (first_indep p x y y).trans he.symm
  have co := joint15 p x y r P Q comm hk hd dp dq cp cq N δ hxy hx hy hi hr
  change H q (fun i => b (V i)-a (Y i)) X-H p y x ≤ c*δ at co
  rw [← he] at co
  have bound := extension q X Y V a b N δ c hj hhx hhy hhv h0 h1 h2 indep co
  have hcpos : 0 < 5+c := by dsimp [c]; positivity
  have hdiv : N/(5+c) ≤ δ := (div_le_iff₀ hcpos).mpr (by linarith)
  change T ≤ _
  calc
    T ≤ 2*N-N/(5+c) := by linarith
    _ = _ := by dsimp [c];ring

end
end Projections.Joint
