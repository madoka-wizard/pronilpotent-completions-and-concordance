module

public import Parafree.ProRelative
import Lean.Elab.Tactic.Omega

/-!
# Evaluation of a family of values on the cosets
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z b

open Relative
open scoped MonoidAlgebra

variable {G K : Type u} [Group G] [Group K] {i : K →* G} {k : Type b} [CommRing k]
  {H A : Subgroup G}

abbrev cosProj (k : Type b) [CommRing k] (H : Subgroup G) :
    Perm k H →ₗ[k] ((G ⧸ H) →₀ k) :=
  ((ideal k H).restrictScalars k).liftQ (Relative.proj k H)
    (fun _ hx => Relative.proj_zero k hx)

theorem cosProj_unit (k : Type b) [CommRing k] (H : Subgroup G) (g : G) :
    cosProj k H ((ideal k H).mkQ (unitVec k g)) = Finsupp.single (QuotientGroup.mk g) 1 :=
  proj_unitVec k H g

def vectors (k : Type b) [CommRing k] (H : Subgroup G) :
    Rel k H →ₗ[k] ((G ⧸ H) →₀ k) :=
  (cosProj k H).comp ((relImage k H ⊤).subtype.restrictScalars k)

theorem vectors_dr (k : Type b) [CommRing k] (H : Subgroup G) (g : G) :
    vectors k H (dr k H g) = Finsupp.single (QuotientGroup.mk g) 1 -
      Finsupp.single (QuotientGroup.mk 1) 1 := by
  change Relative.proj k H (unitVec k g - 1) = _
  rw [map_sub,proj_unitVec,← unitVec_one k (G := G),proj_unitVec]

variable {Y : Type v} [AddCommGroup Y] [Module k Y]

def drEval (k : Type b) [CommRing k] (H : Subgroup G)
    {Y : Type v} [AddCommGroup Y] [Module k Y] (b : G → Y) : Rel k H →ₗ[k] Y :=
  (Finsupp.linearCombination k (fun x : G ⧸ H => b x.out)).comp (vectors k H)

theorem drEval_apply (b : G → Y) (hb : ∀ g h, g⁻¹*h ∈ H → b g = b h) (g : G) :
    drEval k H b (dr k H g) = b g - b 1 := by
  rw [drEval,LinearMap.comp_apply,vectors_dr,map_sub,Finsupp.linearCombination_single,
    Finsupp.linearCombination_single,one_smul,one_smul]
  exact congrArg₂ (· - ·) (hb _ _ (QuotientGroup.eq.mp (QuotientGroup.out_eq' _)))
    (hb _ _ (QuotientGroup.eq.mp (QuotientGroup.out_eq' _)))

theorem dr_ext {f g : Rel k H →ₗ[k] Y} (h : ∀ a, f (dr k H a) = g (dr k H a)) :
    f = g := by
  apply LinearMap.ext
  exact dr_induction _ h (by rw [map_zero,map_zero])
    (fun a b ha hb => by rw [map_add,map_add,ha,hb])
    (fun a ha => by rw [map_neg,map_neg,ha])
    (fun r a ha => by rw [map_smul,map_smul,ha])

theorem rel_ground_projective (k : Type b) [CommRing k] (H : Subgroup G) :
    Module.Projective k (Rel k H) := by
  let f := Finsupp.linearCombination k (fun x : G ⧸ H => dr k H x.out)
  apply Module.Projective.of_split (vectors k H) f
  apply dr_ext
  intro g
  change drEval k H (dr k H) (dr k H g) = dr k H g
  rw [drEval_apply _ (fun g h hg => dr_eq k hg),dr_one,sub_zero]

end Parafree.Pro
