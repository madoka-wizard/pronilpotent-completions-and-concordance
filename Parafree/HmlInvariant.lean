module

public import Parafree.HmlModels
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Coinvariants
import Lean.Elab.Tactic.Omega

/-!
# The two canonical identifications on a normal cover
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cosets

open CategoryTheory Finsupp Cover Family Surface Representation
open scoped MonoidAlgebra

variable {G : Type} [Group G] (R : Type) [CommRing R] (U : Subgroup G) [U.Normal]

def descend : (action R U).Coinvariants →ₗ[R] second R G :=
  Coinvariants.lift (action R U) (inclusion R U).hom
    (fun q => LinearMap.ext (inclusion_action R U q))

abbrev insert (Q : Type) [Group Q] : (Bits →₀ R) →+ (Bits →₀ R[Q]) :=
  Finsupp.mapRange.addMonoidHom (MonoidAlgebra.singleAddHom 1)

theorem insert_single (Q : Type) [Group Q] (s : Bits) (r : R) :
    insert R Q (single s r) = atom s 1 r :=
  Finsupp.mapRange_single (hf := (MonoidAlgebra.singleAddHom (1 : Q) (R := R)).map_zero)

variable {R U} [Finite (G ⧸ U)] (c : Model R U)

include c in
theorem mk_aug (x : Bits →₀ R[G ⧸ U]) :
    Coinvariants.mk (action R U) (c.up x) =
      Coinvariants.mk (action R U) (c.up (insert R _ (push (aug R _) x))) := by
  induction x using Cosets.induction with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | point s q r =>
    have h := Coinvariants.mk_self_apply (action R U) q⁻¹ (c.up (atom s 1 r))
    rw [c.act,atom,push_single,right_single,inv_inv,one_mul] at h
    rw [atom,push_single,aug_single,insert_single]
    exact h

include c in
theorem bijective_descend : Function.Bijective (descend R U) := by
  constructor
  · intro x y he
    obtain ⟨x,rfl⟩ := Coinvariants.mk_surjective _ x
    obtain ⟨y,rfl⟩ := Coinvariants.mk_surjective _ y
    obtain ⟨v,rfl⟩ := c.up.surjective x
    obtain ⟨w,rfl⟩ := c.up.surjective y
    change inclusion R U (c.up v) = inclusion R U (c.up w) at he
    rw [c.inc,c.inc] at he
    rw [mk_aug c v,mk_aug c w,c.down.injective he]
  · intro y
    obtain ⟨v,rfl⟩ := c.down.surjective y
    obtain ⟨w,hw⟩ := push_surj (aug R (G ⧸ U)) aug_surj v
    exact ⟨Coinvariants.mk _ (c.up w),(c.inc w).trans (congrArg c.down hw)⟩

include c in
theorem injective_transfer : Function.Injective (transfer R U) := by
  intro x y he
  obtain ⟨v,rfl⟩ := c.down.surjective x
  obtain ⟨w,rfl⟩ := c.down.surjective y
  let _ := Fintype.ofFinite (G ⧸ U)
  rw [c.tr,c.tr] at he
  exact congrArg c.down (norm_injective R (G ⧸ U) (c.up.injective he))

include c in
theorem range_transfer : LinearMap.range (transfer R U) = (action R U).invariants := by
  let _ := Fintype.ofFinite (G ⧸ U)
  ext a
  obtain ⟨x,rfl⟩ := c.up.surjective a
  rw [LinearMap.mem_range,Representation.mem_invariants]
  constructor
  · rintro ⟨b,hb⟩ q
    obtain ⟨y,rfl⟩ := c.down.surjective b
    rw [c.tr] at hb
    rw [c.act,(norm_iff R (G ⧸ U) x).mp ⟨y,c.up.injective hb⟩ q]
  · intro h
    obtain ⟨y,hy⟩ := (norm_iff R (G ⧸ U) x).mpr fun q =>
      c.up.injective ((c.act q x).symm.trans (h q))
    exact ⟨c.down y,(c.tr y).trans (congrArg c.up hy)⟩

end Parafree.Pro.Homology.Cosets
