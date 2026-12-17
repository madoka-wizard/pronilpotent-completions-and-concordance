module

public import Parafree.ProNoFixed
import Lean.Elab.Tactic.Omega

/-!
# Lifts before imposing equivariance on the coset representatives
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z b

open Relative Almost
open scoped MonoidAlgebra

variable {K G : Type u} [Group K] [Group G] {i : K →* G} {H : Subgroup G}
  {k : Type b} [CommRing k] {Y : Type v} [AddCommGroup Y] [Module k[K] Y]
  {T : Type w} [AddCommGroup T] [Module k[K] T]

/-- Lift an additive cocycle of a free group through a module epimorphism. -/
theorem lift_free_cross [IsFreeGroup K] (f : Y →ₗ[k[K]] T)
    (hf : Function.Surjective f) (z : K → T)
    (hz : ∀ g h, z (g*h) = z g + unitVec k g • z h) :
    ∃ c : K → Y, (∀ g, f (c g) = z g) ∧ ∀ g h, c (g*h) = c g + unitVec k g • c h := by
  let U := (⊤ : Subgroup K)
  let d : Displacement k U T := ⟨fun g => z g.val,fun g h => hz _ _⟩
  let _ := projective_ideal k U
  obtain ⟨l,hl⟩ := Module.projective_lifting_property f d.lift hf
  let a (g : K) : U := ⟨g,Subgroup.mem_top _⟩
  refine ⟨fun g => l (delta k U (a g)),fun g => ?_,fun g h => ?_⟩
  · exact (DFunLike.congr_fun hl (delta k U (a g))).trans (d.lift_delta _)
  change l (delta k U (a g * a h)) = _
  rw [delta_mul,map_add,map_smul]

variable (E : AffineImage i H)

theorem AffineImage.in_image (g : K) (v : E.V) :
    g • v ∈ Set.range E.val ↔ v ∈ Set.range E.val := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(E.move g⁻¹ x).trans (by rw [hx,inv_smul_smul])⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,E.move g x⟩

theorem AffineImage.raw_lift (f : Y →ₗ[k[K]] T) (hf : Function.Surjective f)
    (z : G → T) (he : ∀ g h, g⁻¹*h ∈ H → z g = z h) :
    ∃ w : E.V → Y, ∀ g, f (w (E.val g)) = z g := by
  classical
  choose t ht using fun x => hf (z x)
  let w (v : E.V) := if h : v ∈ Set.range E.val then t h.choose else 0
  refine ⟨w,fun g => ?_⟩
  have h : E.val g ∈ Set.range E.val := ⟨_,rfl⟩
  rw [show w (E.val g) = t h.choose from dif_pos h,ht]
  exact he _ _ ((E.eq _ _).mp h.choose_spec)

end Parafree.Pro
