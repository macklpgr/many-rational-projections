import Projections.ManyLocalPivot

/-! Recover at least the original edge density on the selected vertical
values, up to a factor four, while retaining bounded doubling. -/

namespace Projections.ManyLocal.Pivot
open Finset Real
open Projections.Local (sz sz_pos sz_inj sz_nonneg sz_mono sz_union sz_sdiff sz_fiber sum_const_sz popular)
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [Module ℚ G] [DecidableEq G]
variable {D : Finset (Option ℚ)} {E F : Finset (G × G)} {A B : Finset G}
variable {N : ℕ}


omit [Module ℚ G] [AddCommGroup G] in
private lemma mass (h : ∀ y ∈ A, sz E ≤ 2*(N:ℝ)*sz (E.filter fun p => p.2 = y)) :
    sz E * sz A ≤ 2*(N:ℝ)*sz (E.filter fun p => p.2 ∈ A) := by
  rw [sz_fiber Prod.snd (B:=A) (fun _ hp => (mem_filter.mp hp).2),
    mul_sum, mul_comm (sz E), ← sum_const_sz]
  refine sum_le_sum fun y hy => (h y hy).trans ?_
  refine mul_le_mul_of_nonneg_left (sz_mono ?_) (by positivity)
  intro p hp
  obtain ⟨hp,e⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp,e.symm ▸ hy⟩,e⟩

private lemma difference (cap : Cap D E N) (hs : ∀ p ∈ E, p.2 ∈ A) (hp : 0 < N) :
    sz ((trim E Prod.fst N).image Prod.fst - A) * (sz E / (2*N)) ≤
      N * sz (A+A) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hp
  let f : G × G → G := fun p => p.1+p.2
  have hw : sz (E.image f) ≤ N := Nat.cast_le.mpr cap.sum
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (sz_nonneg _))
  refine popular _ _ _ (fun c w => w-c) (fun _ _ _ h => sub_right_injective h) ?_
  intro c hc
  obtain ⟨x,hx,t,ht,rfl⟩ := mem_sub.mp hc
  have hq : sz E / (2*N) ≤ sz (E.filter fun p => p.1 = x) := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact trim_high E Prod.fst N x hx
  refine hq.trans (sz_inj f ?_ ?_)
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_image_of_mem _ hp,mem_add.mpr ⟨_,hs _ hp,t,ht,?_⟩⟩
    unfold f
    rw [he]
    abel
  · intro p hp q hq e
    have hx := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    unfold f at e
    rw [hx] at e
    exact Prod.ext hx (add_left_cancel e)

omit [Module ℚ G] in
private lemma doubling {C d n : ℝ} (ha : A.Nonempty) (hb : B.Nonempty)
    (hc : 1 ≤ C) (hd : 1 ≤ d) (hl : n-C*d ≤ log (sz A))
    (hm : log (sz (A-A)) ≤ n+C*d)
    (h : log (sz (B-A)) ≤ n+(2*C+3)*d) :
    let S := A ∪ B
    log (sz (S+S)) ≤ n+(11*C+16)*d ∧ log (sz (S-S)) ≤ n+(11*C+16)*d := by
  intro S
  have hs : S.Nonempty := ha.mono subset_union_left
  have hp := sz_pos.mpr ha
  have hcd := mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans hd)
  have hsa := sz_pos.mpr (hs.sub ha)
  have hsa' : log (sz (S-A)) ≤ n+(2*C+4)*d := by
    have hsub : S-A ⊆ (A-A) ∪ (B-A) := by
      intro c hc
      obtain ⟨b,hb,t,ht,rfl⟩ := mem_sub.mp hc
      rcases mem_union.mp hb with h|h
      · exact mem_union_left _ (mem_sub.mpr ⟨_,h,_,ht,rfl⟩)
      · exact mem_union_right _ (mem_sub.mpr ⟨_,h,_,ht,rfl⟩)
    let z := n+(2*C+3)*d
    have h₁ : sz (A-A) ≤ exp z :=
      (log_le_iff_le_exp (sz_pos.mpr (ha.sub ha))).mp
        (hm.trans <| by unfold z; linarith only [hcd,hd])
    have h₂ : sz (B-A) ≤ exp z := (log_le_iff_le_exp (sz_pos.mpr (hb.sub ha))).mp h
    have heu : sz (S-A) ≤ 2*exp z := by
      rw [two_mul]
      exact (sz_mono hsub).trans ((sz_union _ _).trans (add_le_add h₁ h₂))
    have hu := log_le_log hsa heu
    rw [log_mul (by norm_num) (exp_pos z).ne',log_exp] at hu
    unfold z at hu
    linarith only [hu,hd,log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have htri : sz (S-S) * sz A ≤ sz (S-A) * sz (S-A) := by
    unfold sz
    exact_mod_cast ruzsa_triangle_inequality_sub_sub_sub S A S
  have hm' := log_le_log (mul_pos (sz_pos.mpr (hs.sub hs)) hp) htri
  rw [log_mul (sz_pos.mpr (hs.sub hs)).ne' hp.ne',log_mul hsa.ne' hsa.ne'] at hm'
  have hp' := log_le_log (mul_pos (sz_pos.mpr (hs.add hs)) (sz_pos.mpr hs))
    (Local.sz_add_le_sq hs)
  rw [log_mul (sz_pos.mpr (hs.add hs)).ne' (sz_pos.mpr hs).ne',log_pow,Nat.cast_ofNat] at hp'
  exact ⟨by linarith only [hp',hm',hl,hsa',log_le_log hp (sz_mono (show A ⊆ S from subset_union_left))],
    by linarith only [hm',hl,hsa',hd,hcd]⟩

universe u

/-- The additive loss two in the vertical density estimate does not
depend on the input count. The coefficient on d is absolute. -/
theorem localize_pivot :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : Type u) [AddCommGroup G] [Module ℚ G] [DecidableEq G]
      (D : Finset (Option ℚ)) (E : Finset (G × G)) (N : ℕ) (d : ℝ),
      Cap D E N → 0 < N → E.Nonempty → C ≤ d → 2*log N - log (sz E) ≤ d →
      ∃ (F : Finset (G × G)) (A S : Finset G), F ⊆ E ∧ F.Nonempty ∧
        (∀ p ∈ F, p.1 ∈ S ∧ p.2 ∈ S ∧ p.2 ∈ A) ∧
        log (sz A)+log N-log (sz F) ≤ 2*log N-log (sz E)+2 ∧
        2*log N-C*d ≤ log (sz F) ∧
        log (sz (S+S)) ≤ log N+C*d ∧ log (sz (S-S)) ≤ log N+C*d := by
  obtain ⟨C,hC,pick⟩ := select.{u}
  refine ⟨11*C+16,by linarith only [hC],?_⟩
  intro G _ _ _ D E N d cap hp he hd hdef
  have hd₀ : C ≤ d := by linarith only [hC,hd]
  have hd₁ := hC.trans hd₀
  have hn : 0 < (N:ℝ) := by exact_mod_cast hp
  obtain ⟨A,ha,hdeg,hlo,hadd,hsub⟩ := pick G D E N d cap hp he hd₀ hdef
  let J := E.filter fun p => p.2 ∈ A
  have hj : sz E * sz A ≤ 2*(N:ℝ)*sz J := mass hdeg
  have hsa := sz_pos.mpr ha
  have hl := mul_pos (sz_pos.mpr he) hsa
  have hjp := pos_of_mul_pos_right (hl.trans_le hj) (by positivity)
  have hcap : Cap D J N := cap.mono (filter_subset _ _)
  let F := trim J Prod.fst N
  have hf : sz J ≤ 2*sz F := trim_half J Prod.fst N hp hcap.x
  have hfp := pos_of_mul_pos_right (hjp.trans_le hf) (by norm_num : (0:ℝ) ≤ 2)
  have hF := sz_pos.mp hfp
  let B := F.image Prod.fst
  have hb : B.Nonempty := hF.image _
  have h₂ := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have hjl := log_le_log hl hj
  rw [log_mul (sz_pos.mpr he).ne' hsa.ne', log_mul (by positivity) hjp.ne',
    log_mul (by norm_num) hn.ne'] at hjl
  have hfl := log_le_log hjp hf
  rw [log_mul (by norm_num) hfp.ne'] at hfl
  have hdiff : log (sz (B-A)) ≤ log N+(2*C+3)*d := by
    have hba := sz_pos.mpr (hb.sub ha)
    have h := log_le_log (mul_pos hba (div_pos hjp (by positivity)))
      (difference hcap (A:=A) (fun _ h => (mem_filter.mp h).2) hp)
    change log (sz (B-A) * (sz J/(2*N))) ≤ _ at h
    rw [log_mul hba.ne' (by positivity),log_div hjp.ne' (by positivity),
      log_mul (by norm_num) hn.ne',log_mul hn.ne' (sz_pos.mpr (ha.add ha)).ne'] at h
    linarith only [h,hjl,h₂,hadd,hlo,hdef,hd₁]
  have hf' : F ⊆ J := trim_sub ..
  refine ⟨F,A,A ∪ B,hf'.trans (filter_subset _ _),hF,?_,?_,?_,
    doubling ha hb hC hd₁ hlo hsub hdiff⟩
  · intro p h
    have ha' := (mem_filter.mp (hf' h)).2
    exact ⟨mem_union_right _ (mem_image_of_mem _ h),mem_union_left _ ha',ha'⟩
  · linarith only [hjl,hfl,h₂]
  · linarith only [hjl,hfl,h₂,hlo,hdef,hd₁,
      mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hd₁)]

end
end Projections.ManyLocal.Pivot
