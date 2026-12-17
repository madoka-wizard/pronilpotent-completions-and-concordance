module

public import Parafree.HmlFiniteCocycle
public import Parafree.HmlUpper
public import Mathlib.LinearAlgebra.FreeModule.PID
import Lean.Elab.Tactic.Omega

/-!
# Finite generation and freeness in degree two for finitely generated subgroups
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Central

open Surface Coeff groupHomology Finsupp

variable (G : Type) [Group G]

/-- The two-chains modulo three-boundaries need not be finitely generated. -/
abbrev Quot := (G × G →₀ ℤ) ⧸ boundaries₂ (T ℤ G ℤ)

def quotient : (G × G →₀ ℤ) →+ Quot G := (boundaries₂ (T ℤ G ℤ)).mkQ.toAddMonoidHom

theorem quotient_zero (x : G × G →₀ ℤ) :
    quotient G x = 0 ↔ x ∈ boundaries₂ (T ℤ G ℤ) :=
  Submodule.Quotient.mk_eq_zero _

theorem quotient_closed : Closed (fun x y : G => quotient G (single (x,y) 1)) := by
  intro x y z
  rw [← map_sub,← map_add,← map_sub]
  apply (quotient_zero G _).mpr
  exact ⟨single (x,y,z) 1,d₃₂_single (A := T ℤ G ℤ) (x,y,z) 1⟩

def embed : second ℤ G →+ Quot G :=
  descend _ (pi₂_surj (T ℤ G ℤ))
    ((quotient G).comp (cycles₂ (T ℤ G ℤ)).subtype.toAddMonoidHom)
    fun x hx => (quotient_zero G x.val).mpr ((pi₂_kernel x).mp hx)

theorem embed_cycle (x : cycles₂ (T ℤ G ℤ)) : embed G (pi₂ _ x) = quotient G x.val :=
  descend_apply _ _ _ _ _

theorem embed_injective : Function.Injective (embed G) := by
  intro x y h
  obtain ⟨z,hz⟩ := pi₂_surj (T ℤ G ℤ) (x-y)
  have he : quotient G z.val = 0 := by rw [← embed_cycle,hz,map_sub,h,sub_self]
  exact sub_eq_zero.mp (hz.symm.trans ((pi₂_kernel z).mpr ((quotient_zero G _).mp he)))

theorem finite_second [Group.IsFinitelyPresented G] : Module.Finite ℤ (second ℤ G) := by
  obtain ⟨U,hU,t,ht⟩ := finite_primitive (quotient_closed G)
  have h (x : second ℤ G) : embed G x ∈ U := by
    obtain ⟨z,rfl⟩ := pi₂_surj (T ℤ G ℤ) x
    rw [embed_cycle]
    apply (Submodule.Quotient.mk_eq_zero U).mp
    exact evaluates_zero (U.mkQ.toAddMonoidHom.comp (quotient G)) t ht z
  let l : second ℤ G →+ U :=
    AddMonoidHom.mk' (fun x => ⟨embed G x,h x⟩)
      fun x y => Subtype.ext (map_add (embed G) x y)
  exact Module.Finite.of_injective (overZ l) fun _ _ he => embed_injective G (congrArg Subtype.val he)

theorem free_of_finite (D : Type) [AddCommGroup D] [m : Module ℤ D]
    [Module.Finite ℤ D] [IsAddTorsionFree D] : Module.Free ℤ D := by
  have he : m = AddCommGroup.toIntModule D := Subsingleton.elim _ _
  subst m
  exact Module.free_of_finite_type_torsion_free'

theorem local_second {α : Type} (H : Subgroup (P α)) (h : H.FG) :
    Module.Finite ℤ (second ℤ H) ∧ Module.Free ℤ (second ℤ H) := by
  let _ := finitely_presented H h
  have hf := finite_second H
  have ht := second_torsionFree H.subtype_injective (Surface.trivial ℤ H)
  exact ⟨hf, free_of_finite _⟩

end Parafree.Pro.Homology.Central
