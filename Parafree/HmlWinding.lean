module

public import Parafree.HmlTwoArcs

/-!
# Computing the group of a circle from two arcs
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

namespace Arcs

variable {X G : Type} [TopologicalSpace X] [Group G] (A : Arcs X)

theorem prescribed (u : G) :
    ∃ φ : FundamentalGroup X A.o →* G, φ (cls A.loop) = u := by
  let b (i : Bool) (_ : X) := if i then u else 1
  let a := A.sides.assemble 1 b
  have he : Gauge (A.U ∩ A.V) 1 1 a := by
    apply A.sides.from_parts
    intro i _ _
    refine ⟨A.sides.part i,self_mem_nhdsWithin,?_⟩
    intro x hx y hy
    unfold a
    rw [A.sides.assembled _ _ hx,A.sides.assembled _ _ hy]
    simp [b]
  obtain ⟨w,hw,h₁,h₂⟩ := he.paste A.closed (Flat.one _) (Flat.one _) A.cover
  obtain ⟨φ,hφ⟩ := hw.holonomy A.o
  have hs (x y : X) (p : Path x y) : (Flat.one (G := G) univ).weight p = 1 := by
    apply (Flat.follows _ _).unique
    exact ⟨1,fun _ => ⟨univ,univ_mem,fun _ _ _ _ => one_mul _⟩,by simp⟩
  have hp := h₁.weight (Flat.one univ) hw (p := A.p) (A.cu.joinedIn _ A.left.1 _ A.right.1).somePath_mem
  have hq := h₂.weight (Flat.one univ) hw (p := A.q) (A.cv.joinedIn _ A.left.2 _ A.right.2).somePath_mem
  have h₀ : a A.o = 1 := A.sides.assembled _ b A.first
  have h₃ : a A.r = u := A.sides.assembled _ b A.second
  rw [hs,h₀,h₃,inv_one,one_mul] at hp
  simp only [hs,Pi.one_apply,inv_one,one_mul,mul_one] at hq
  refine ⟨φ,?_⟩
  apply inv_injective
  have hv := (hφ A.loop).unique (hw.follows _)
  rw [hv,loop,Flat.join,Flat.back,← hq,inv_one,mul_one]
  exact eq_inv_of_mul_eq_one_left hp.symm

variable [CompactSpace X] [T2Space X]

theorem ext {φ ψ : FundamentalGroup X A.o →* G} (h : φ (cls A.loop) = ψ (cls A.loop)) :
    φ = ψ := by
  have := A.connected
  obtain ⟨s⟩ := A.lc.short
  have he (θ : FundamentalGroup X A.o →* G) (p : Path A.o A.o) :
      ((s.flat A.o).map θ).weight p = (θ (cls p))⁻¹ := by
    rw [← map_inv]
    exact (Flat.follows _ _).unique ((s.travels A.o p).map θ)
  refine MonoidHom.ext fun y => ?_
  obtain ⟨p,rfl⟩ := cls_surj y
  apply inv_injective
  rw [← he φ,← he ψ]
  apply A.detect
  rw [he,he,h]

theorem winding : ∃ e : FundamentalGroup X A.o ≃* Multiplicative ℤ,
    e (cls A.loop) = Multiplicative.ofAdd 1 := by
  obtain ⟨φ,hφ⟩ := A.prescribed (Multiplicative.ofAdd (1 : ℤ))
  let ρ := zpowersHom _ (cls A.loop)
  have hr : ρ (Multiplicative.ofAdd 1) = cls A.loop := by
    unfold ρ
    rw [zpowersHom_apply]
    exact zpow_one _
  have hl : ρ.comp φ = MonoidHom.id _ := by
    apply A.ext
    rw [MonoidHom.comp_apply,hφ,hr]
    rfl
  have hh : φ.comp ρ = MonoidHom.id _ := by
    apply MonoidHom.ext_mint
    rw [MonoidHom.comp_apply,hr,hφ]
    rfl
  have hb : Function.Bijective φ := Function.bijective_iff_has_inverse.mpr
    ⟨ρ,DFunLike.congr_fun hl,DFunLike.congr_fun hh⟩
  exact ⟨MulEquiv.ofBijective φ hb,hφ⟩

end Arcs

end Parafree.Pro.Homology.Transport

end

