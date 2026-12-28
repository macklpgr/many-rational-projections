/- Adapted from Astra, sum-difference-rational-complexity, Apache-2.0.
   Modified for this project. General variational multiplier and explicit
   entropy certificate with a single joint observation. -/
import Projections.JointReuse

namespace Projections.Joint
open SlopesFinite SlopesFinite.State SlopesFinite.Polynomial ReuseEntropy
  ReuseEntropy.IndependentBlocks
open scoped BigOperators
noncomputable section

theorem iterate {J m : ℕ} (hm : 1 ≤ m)
    {M g : ℝ} (hM : 0 < M) (hg : 0 ≤ g)
    (hp : (1+g)*((1+1/M)^J-1) ≤ 1) {E ε Δ : ℝ} (hε : 0 ≤ ε) (u : ℕ → ℝ) (h0 : u 0 = 0)
    (hbudget : 0 ≤ E+ε-((1+1/M)-1)*Δ)
    (step : ∀ t < J, u (t+1) ≤ (1+1/M)*u t + E + (m:ℝ)^t*ε
        - ((1+1/M)-1)*Δ) :
    Δ + (1+g)*u J ≤ M*(E+(m:ℝ)^J*ε) := by
  let K := 1+1/M
  let B := E+(m:ℝ)^J*ε-(K-1)*Δ
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hb : 0 ≤ B := by
    change 0 ≤ E+ε-(K-1)*Δ at hbudget
    dsimp only [B]
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=J) hm') hε]
  have e : M*(K-1) = 1 := by dsimp [K]; field_simp; ring
  have hrec (t) : M*(K^(t+1)-1) = K*(M*(K^t-1))+1 := by
    rw [pow_succ]
    linarith only [e]
  have bound : ∀ t ≤ J, u t ≤ M*(K^t-1)*B := by
    intro t
    induction t with
    | zero => intro _; simp [h0]
    | succ t ih =>
      intro ht
      have hlt : t < J := Nat.lt_of_succ_le ht
      have hmε := pow_le_pow_right₀ hm' hlt.le
      have hstep : u (t+1) ≤ K * u t + B := by
        dsimp [B,K]
        linarith [step t hlt,mul_le_mul_of_nonneg_right hmε hε]
      calc
        _ ≤ K*u t+B := hstep
        _ ≤ K*(M*(K^t-1)*B)+B :=
          add_le_add (mul_le_mul_of_nonneg_left (ih hlt.le) hk) le_rfl
        _ = M*(K^(t+1)-1)*B := by rw [hrec]; ring
  have hlast : (1+g)*u J ≤ M*B := by
    calc
      _ ≤ (1+g)*(M*(K^J-1)*B) := mul_le_mul_of_nonneg_left (bound J le_rfl) (by positivity)
      _ = (1+g)*(K^J-1)*(M*B) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hp
  have hfin : Δ + M*B = M*(E+(m:ℝ)^J*ε) := by
    unfold B
    rw [mul_sub,←mul_assoc M (K-1),e,one_mul]
    ring
  change Δ + (1+g)*u J ≤ M*(E+(m:ℝ)^J*ε)
  linarith only [hfin,hlast]

variable {G J : Type} [AddCommGroup G] [Fintype J] [DecidableEq J]
attribute [local instance] State.finite

set_option maxHeartbeats 1200000 in
theorem potential (Z : State G) (b : J → G →+ G) (i0 : J) (hi : b i0 = AddMonoidHom.id G)
    (comm : ∀ i j x, b i (b j x) = b j (b i x)) (d : ℕ) {M g : ℝ} (hM : 0 < M) (hg : 0 ≤ g)
    (hp : (1+g)*((1+1/M)^d-1) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : State G, Y.same Z ∧
      Z.H0-h Y + (1+g)*(h (tensor (wordMap b d) Y)-h Y) ≤
        M*(Φ b Z.bare-Z.H0+(Fintype.card J:ℝ)^d*ε) := by
  let K := 1+1/M
  let E := Φ b Z.bare-Z.H0
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  obtain ⟨Y,same,hδ,h7,_,step⟩ := eq7_8_10 Z b i0 hi K hK hε
  change Φ b Y-h Y ≤ E+ε-(K-1)*(Z.H0-h Y) at h7
  let W := fun n => tensor (wordMap b n) Y
  let u := fun n => h (W n)-h Y
  have hu0 : u 0 = 0 := by
    have he : h Y = h (W 0) := h_Iso (unitTensor Y (fun _ : Fin 1 => AddMonoidHom.id G) rfl)
    dsimp only [u]
    rw [← he,sub_self]
  have hnext (n : ℕ) : Φ b (W n) = h (W (n+1)) :=
    h_Iso (flattenTensor Y b (wordMap b n))
  have recstep (n : ℕ) (_ : n < d) : u (n+1) ≤ K*u n + E + (Fintype.card J:ℝ)^n*ε - (K-1)*(Z.H0-h Y) := by
    have hg := tensor_growth b Y K ε step (wordMap b n) (idWord i0 n)
      (wordId b i0 hi n) (wordComm b comm n)
    change Φ b (W n)-Φ b Y ≤ K*(h (W n)-h Y)+((Fintype.card (Word J n):ℝ)-1)*ε at hg
    rw [wordCard,Nat.cast_pow] at hg
    change h (W (n+1))-h Y ≤ K*(h (W n)-h Y)+E+(Fintype.card J:ℝ)^n*ε - (K-1)*(Z.H0-h Y)
    rw [← hnext]
    linarith
  let : Nonempty J := ⟨i0⟩
  exact ⟨Y,same,iterate Fintype.card_pos hM hg hp hε.le u hu0 (hδ.trans h7) recstep⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One row for each signed term. The identity comparison is allowed to
use the same labels as the rows, even for a singular action. -/
theorem reuse_bound (Y : State G) (n : ι → ℕ) (hn : ∀ i, 0 < n i) (α : ι → G →+ G) (b : ι → Bool)
    (a : J → G →+ G) (j : J) (hj : a j = AddMonoidHom.id G) (row : (Σ i, Fin (n i)) ↪ J) (ids : ∀ i, Fin (n i+1) ↪ J)
    (hrow : ∀ ij, a (row ij) = α ij.1) (hid : ∀ i j, a (ids i j) = AddMonoidHom.id G)
    {g : ℝ} (hw : (∑ i, (1:ℝ)/n i) ≤ g) :
    H (prod Y.law Y.law) (fun w => ∑ i, α i (chooseInput Y.value (b i) w))
      (split Y.side Y.side) ≤ Y.h + (1+g)*(Φ a Y-Y.h) := by
  have hr := listEntropy_mono_embedding Y.law Y.value Y.side a row
  have he : a ∘ row = fun ij => α ij.1 := funext hrow
  rw [he] at hr
  have hU : 0 ≤ Φ a Y-Y.h := sub_nonneg.mpr
    (listEntropy_ge Y.law Y.value Y.side a j hj)
  have hl : (∑ i, (h (iidPrefix Y (n i)) - h (iidPrefix Y (n i - 1)))) ≤ g*(Φ a Y-Y.h) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw hU)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (Nat.cast_pos.mpr (hn i)),mul_comm]
    have hs := eq12_in_list Y a (n i) (ids i) (hid i)
    exact hs.1.trans hs.2
  apply (reuse Y n hn α b).trans
  exact (add_le_add hr hl).trans_eq (by change Φ a Y + _ = _; ring)

set_option maxHeartbeats 1200000 in
theorem certificate (Z : State G) (B : J → G →+ G) (i0 : J) (hi : B i0 = AddMonoidHom.id G)
    (comm : ∀ i j x, B i (B j x) = B j (B i x)) (d : ℕ) (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (α : ι → G →+ G) (b : ι → Bool) (f : G × G → G)
    (hf : ∀ w : G × G, (∑ i, α i (chooseInput id (b i) w)) = f w)
    (row : (Σ i, Fin (n i)) ↪ Word J d) (ids : ∀ i, Fin (n i+1) ↪ Word J d)
    (hrow : ∀ ij, wordMap B d (row ij) = α ij.1)
    (hid : ∀ i j, wordMap B d (ids i j) = AddMonoidHom.id G)
    {M g : ℝ} (hM : 0 < M) (hw : (∑ i, (1:ℝ)/n i) ≤ g)
    (hp : (1+g)*((1+1/M)^d-1) ≤ 1) :
    entropy (prod Z.law Z.law) (f ∘ split Z.value Z.value) - Z.H0 ≤ M*(Φ B Z.bare-Z.H0) := by
  let m : ℝ := Fintype.card J
  let E := Φ B Z.bare - Z.H0
  let : Nonempty J := ⟨i0⟩
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  apply remove_error (c:=M*m^d) (by positivity)
  intro ε hε
  obtain ⟨Y,same,h2⟩ := potential Z B i0 hi comm d hM ((Finset.sum_nonneg (fun i _ => by positivity)).trans hw) hp hε
  have hs := reuse_bound Y n hn α b (wordMap B d) (idWord i0 d) (wordId B i0 hi d) row ids hrow hid hw
  have hx : (fun w : Y.Ω × Y.Ω => ∑ i, α i (chooseInput Y.value (b i) w)) =
      f ∘ split Y.value Y.value := by
    funext w
    rw [Function.comp_apply,← hf]
    apply Finset.sum_congr rfl
    intro i _
    cases b i <;> rfl
  rw [hx] at hs
  have hu := uncondition_pair Y.law Y.value Y.side f
  have hsame := sameLaw_iid Y.law Z.law Y.value Z.value same f
  have hsame0 := entropy_eq_of_sameLaw Y.law Z.law Y.value Z.value same
  rw [hsame,hsame0] at hu
  change Z.H0-Y.h + (1+g)*(Φ (wordMap B d) Y-Y.h) ≤ M*(E+m^d*ε) at h2
  change entropy _ (f ∘ split Z.value Z.value) ≤ H _ _ _ + 2*(Z.H0-Y.h) at hu
  change _ ≤ M*E + _
  linarith only [hu,h2,hs]
end
end Projections.Joint
