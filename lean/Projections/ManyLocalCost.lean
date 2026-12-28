import Projections.ManyLocalStep

/-! Two injective encodings for differences from a fixed reference set. -/

namespace Projections.ManyLocal
open Finset Real
open Projections.Local (sz sz_pos sz_inj sz_nonneg sz_mono sz_union sz_sdiff sz_fiber sum_const_sz popular)
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [Module ℚ G] [DecidableEq G]
variable {D : Finset (Option ℚ)} {E F : Finset (G × G)} {U A R : Finset G}

def spill (i : Link) (f g : ℚ) (p : G × G) := f • proj i.1 p - g • proj i.2 p
def merge (f g : ℚ) (p : G × G) := f • p.1 + g • p.2

def spread (f g : ℚ) (A R : Finset G) :=
  A.image (fun a => g • a) - R.image (fun t => f • t)

/-- For each difference choose one representation ga−ft. The three records
a−y, t+x and fx+gy recover that difference, and then recover the mark. -/
theorem reference_cost {f g : ℚ} (hF : F ⊆ R ×ˢ R) (A : Finset G) :
    sz (spread f g A R) * sz F ≤ sz (A-R) * sz (R+R) * sz (F.image (merge f g)) := by
  have sel (z : G) (hz : z ∈ spread f g A R) :
      ∃ a t : G, a ∈ A ∧ t ∈ R ∧ g • a - f • t = z := by
    obtain ⟨u,hu,v,hv,e⟩ := mem_sub.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    exact ⟨a,t,ha,ht,e⟩
  choose! a t ha ht he using sel
  rw [← sz_prod,← sz_prod,← sz_prod]
  refine sz_inj (fun p : G × (G × G) =>
    ((a p.1 - p.2.2, t p.1 + p.2.1), merge f g p.2)) ?_ ?_
  · rintro ⟨z,p⟩ hz
    obtain ⟨hz,hp⟩ := mem_product.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp (hF hp)
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_sub.mpr ⟨_,ha z hz,_,hy,rfl⟩,
      mem_add.mpr ⟨_,ht z hz,_,hx,rfl⟩⟩,mem_image_of_mem _ hp⟩
  · rintro ⟨z,p⟩ hz ⟨w,r⟩ hw eq
    obtain ⟨hx,hm⟩ := Prod.mk.inj eq
    obtain ⟨hy,hx⟩ := Prod.mk.inj hx
    have recover (v : G) (hv : v ∈ spread f g A R) (u : G × G) :
        g • (a v - u.2) - f • (t v + u.1) + merge f g u = v := by
      refine Eq.trans ?_ (he v hv)
      rw [smul_sub,smul_add,merge]
      abel
    have hwz : z = w := by
      rw [← recover z (mem_product.mp hz).1 p,← recover w (mem_product.mp hw).1 r]
      exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg (g • ·) hy) (congrArg (f • ·) hx)) hm
    subst w
    exact Prod.ext rfl (Prod.ext (add_left_cancel hx) (sub_right_injective hy))

theorem high_cost {i : Link} (hne : i.1 ≠ i.2) {q : ℝ}
    {f g : ℚ} (hf : f ≠ 0) (hg : g ≠ 0) :
    sz (high E U A q i - R) * q ≤ sz (E.image (spill i f g)) * sz (spread f g A R) := by
  refine popular _ _ _ (fun c w => f • c - w)
    (fun _ _ _ he => smul_right_injective G hf (sub_left_injective he)) ?_
  intro c hc
  obtain ⟨b,hb,t,ht,rfl⟩ := mem_sub.mp hc
  refine (mem_filter.mp hb).2.trans (sz_inj (spill i f g) ?_ ?_)
  · intro p hp
    obtain ⟨hp,he,ha⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_image_of_mem _ hp,?_⟩
    refine mem_sub.mpr ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ ht,?_⟩
    rw [spill,he,smul_sub]
    abel
  · intro p hp r hr h
    have h₁ := (mem_filter.mp hp).2.1.trans (mem_filter.mp hr).2.1.symm
    rw [spill,spill,h₁] at h
    exact proj_inj hne h₁ (smul_right_injective G hg (sub_right_injective h))

end
end Projections.ManyLocal
