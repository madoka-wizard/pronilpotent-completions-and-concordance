module

public import Parafree.HmlTopProduct

/-!
# Replacing a product neighborhood and tracking the boundary group
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U V : Set X} {W Z : Set Y}

open Pieces

/-- Projection of the old overlap and the old tube to the same core.
For a circle in dimension five the two fibers have the types of a
thickened 3-sphere and a 4-ball. For a 2-sphere they have the types
of a thickened 2-sphere and a 3-ball. -/
structure ProductTube (U V : Set X) where
  core : Type
  rim : Type
  disk : Type
  [tc : TopologicalSpace core]
  [tr : TopologicalSpace rim]
  [td : TopologicalSpace disk]
  outer : ↥(U ∩ V) ≃ₜ core × rim
  inner : ↥V ≃ₜ core × disk
  simple_rim : TrivialPi rim
  simple_disk : TrivialPi disk
  preserves (z : ↥(U ∩ V)) : (inner (v z)).1 = (outer z).1

attribute [local instance] ProductTube.tc ProductTube.tr ProductTube.td

theorem ProductTube.bijective (t : ProductTube U V) (o : ↥(U ∩ V)) :
    Function.Bijective (k o) :=
  same_coordinate t.outer t.inner (incl inter_subset_right) t.simple_rim t.simple_disk t.preserves o

/-- The complements are identified by a homeomorphism. The path
allows a change of basing point on the common exterior. -/
structure Replacement (U V : Set X) (W Z : Set Y) (o : ↥(U ∩ V)) (p : ↥(W ∩ Z)) where
  old : Pieces U V
  fresh : Pieces W Z
  cut : ProductTube U V
  glue : ↥W ≃ₜ ↥U
  route : Path (glue (u p)) (u o)
  simple : TrivialPi ↥Z

namespace Replacement

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {o : ↥(U ∩ V)} {p : ↥(W ∩ Z)} (d : Replacement U V W Z o p)

def common : FundamentalGroup ↥W (u p) ≃* FundamentalGroup X o.val :=
  ((MulEquiv.ofBijective (FundamentalGroup.map (cmap d.glue) (u p))
    (homeo_pi d.glue (u p))).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath d.route)).trans
    (MulEquiv.ofBijective (j o) (d.old.unchanged o (d.cut.bijective o)))

def surgery : FundamentalGroup X o.val →* FundamentalGroup Y p.val :=
  (j p).comp d.common.symm.toMonoidHom

def attaching : FundamentalGroup ↥(W ∩ Z) p →* FundamentalGroup X o.val :=
  d.common.toMonoidHom.comp (i p)

omit [CompactSpace Y] [T2Space Y] in
theorem relative (a : FundamentalGroup ↥W (u p)) :
    d.surgery (d.common a) = j p a := by
  change j p (d.common.symm (d.common a)) = _
  rw [MulEquiv.symm_apply_apply]

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
include d in
theorem onto_cap : Function.Surjective (k p) :=
  fun _ => ⟨1,(d.simple (v p)).elim _ _⟩

theorem onto : Function.Surjective d.surgery := by
  intro x
  obtain ⟨a,rfl⟩ := (d.fresh.vanKampen p).surj d.onto_cap x
  exact ⟨d.common a,d.relative a⟩

theorem kernel : d.surgery.ker = Subgroup.normalClosure (range d.attaching) := by
  have hk : ((k p).ker : Set _) = univ := eq_univ_of_forall fun x =>
    show k p x = 1 from (d.simple _).elim _ _
  have he := (d.fresh.vanKampen p).kernel d.onto_cap
  rw [hk,image_univ] at he
  have ht : d.surgery.ker = Subgroup.map d.common.toMonoidHom (j p).ker := by
    erw [Subgroup.map_equiv_eq_comap_symm d.common]
    rfl
  erw [ht,he,Subgroup.map_normalClosure _ d.common.toMonoidHom d.common.surjective,← range_comp]
  rfl

/-- If both the new cap and the overlap are simply connected, the
boundary map is preserved by an isomorphism. -/
theorem sphere (h : TrivialPi ↥(W ∩ Z)) :
    ∃ e : FundamentalGroup X o.val ≃* FundamentalGroup Y p.val,
      e.toMonoidHom = d.surgery ∧ ∀ a, e (d.common a) = j p a := by
  have hk : Function.Bijective (k p) :=
    ⟨fun _ _ _ => (h p).elim _ _,d.onto_cap⟩
  have he := d.fresh.unchanged p hk
  have hb : Function.Bijective d.surgery := he.comp d.common.symm.bijective
  exact ⟨MulEquiv.ofBijective _ hb,rfl,d.relative⟩

end Replacement

end Parafree.Pro.Homology.Transport

end

