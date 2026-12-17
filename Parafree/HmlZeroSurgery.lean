module

public import Parafree.HmlCocoreModels

/-!
# Zero surgery on a framed link and the original four-sphere as two adjunctions
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

variable {m : ℕ} (L : SphereLink m)


abbrev Outside := ↥(SphereLink.exterior L)

theorem outside_compact : CompactSpace (Outside L) :=
  isCompact_iff_compactSpace.mp (L.closed_outside planeRadii).isCompact

def tubes (y : Links m) : Round 4 := L.e y.1 (y.2.1.val,y.2.2)

theorem tubes_closed : IsClosedEmbedding (tubes L) := by
  apply Continuous.isClosedEmbedding
  · apply continuous_prod_of_discrete_left.mpr
    exact fun i => (L.chart i).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  rintro ⟨i,z,u⟩ ⟨j,w,v⟩ he
  change L.e i (z.val,u) = L.e j (w.val,v) at he
  obtain rfl := L.separate he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((L.chart _).injective he)
  exact Prod.ext rfl (Prod.ext (Subtype.ext h₁) h₂)

theorem tube_outside (y : Links m) :
    tubes L y ∈ SphereLink.exterior L ↔ ‖y.2.1.val‖ = 1 := by
  rw [tubes,SphereLink.exterior,L.in_outside]
  change y.2.1.val ∉ ball 0 1 ↔ _
  rw [mem_ball_zero_iff,not_lt]
  exact ⟨fun h => le_antisymm (mem_closedBall_zero_iff.mp y.2.1.property) h,fun h => h.ge⟩

def port (w : Joint m) : Outside L := ⟨tubes L (innerEdge w),
  (tube_outside L _).mpr (skin_norm w.2.1)⟩

theorem port_closed : IsClosedEmbedding (port L) :=
  ((tubes_closed L).continuous.comp inner_closed.continuous).subtype_mk _
    |>.isClosedEmbedding fun _ _ h => inner_closed.injective
      ((tubes_closed L).injective (congrArg Subtype.val h))

def original : Gluing (Outside L) (Links m) (Joint m) :=
  ⟨port L,innerEdge,port_closed L,inner_closed⟩

def surgery : Gluing (Outside L) (Feet m) (Joint m) :=
  ⟨port L,outerEdge,port_closed L,outer_closed⟩

abbrev Zero := (surgery L).Space

def reverseMap : C((original L).Space, Round 4) :=
  (original L).desc Subtype.val (tubes L) continuous_subtype_val
    (tubes_closed L).continuous (fun _ => rfl)

theorem recover : Function.Bijective (reverseMap L) := by
  constructor
  · apply Gluing.desc_injective _ _ _ _ _ _ Subtype.val_injective (tubes_closed L).injective
    rintro x ⟨i,z,v⟩ hx
    have h : tubes L (i,z,v) ∈ SphereLink.exterior L := hx ▸ x.property
    obtain ⟨u,rfl⟩ := (on_rim z).mpr ((tube_outside L _).mp h)
    exact ⟨(i,u,v),Subtype.ext hx.symm,rfl⟩
  apply Gluing.desc_surjective
  intro x
  by_cases hx : x ∈ SphereLink.exterior L
  · exact Or.inl ⟨⟨x,hx⟩,rfl⟩
  have ht : x ∈ ⋃ i, L.block planeRadii.hole i := not_not.mp hx
  obtain ⟨i,⟨z,v⟩,hz,rfl⟩ := mem_iUnion.mp ht
  exact Or.inr ⟨(i,⟨z,ball_subset_closedBall hz.1⟩,v),rfl⟩

def sphere_four : (original L).Space ≃ₜ Round 4 := by
  have := outside_compact L
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (recover L))
    (reverseMap L).continuous

end Slicing

end Parafree.Pro.Homology.Transport

end

