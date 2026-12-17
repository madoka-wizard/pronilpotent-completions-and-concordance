module

public import Parafree.HmlCompactProjection

/-!
# A compact simply connected ambient with a marked four-sphere and properly incident balls
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing


/-- The ambient is kept explicit. No manifold condition or assertion
that the marked sphere is the entire topological boundary is implicit. -/
structure Ambient {m : ℕ} (L : SphereLink m) where
  space : Type
  [top : TopologicalSpace space]
  [compact : CompactSpace space]
  [separated : T2Space space]
  [simple : SimplyConnectedSpace space]
  sphere : C(Round 4,space)
  marked : IsClosedEmbedding sphere
  tubes : Framing (Fin m) D3 Filling.Small space
  proper (i z v) : tubes.e i (z,v) ∈ range sphere ↔ ‖v.val‖ = 1
  boundary (i) (z : Filling.Small) (v : Round 2) :
    tubes.e i (z,rim v) = sphere (L.e i (z.val,v))

attribute [instance] Ambient.top Ambient.compact Ambient.separated Ambient.simple

namespace Ambient

variable {m : ℕ} {L : SphereLink m} (W : Ambient L)

def ball (i : Fin m) (v : D3) := W.tubes.e i (Filling.zeroPoint,v)

def exterior : Set W.space := (⋃ i, range (W.tubes.e i))ᶜ

theorem balls :
    (∀ i, IsClosedEmbedding (W.ball i)) ∧
    (∀ i j, i ≠ j → Disjoint (range (W.ball i)) (range (W.ball j))) ∧
    (∀ i v, W.ball i (rim v) = W.sphere (SphereLink.component L i v)) ∧
    (∀ i v, W.ball i v ∈ range W.sphere ↔ ‖v.val‖ = 1) := by
  refine ⟨fun i => ?_,fun i j h => ?_,fun i v => W.boundary i Filling.zeroPoint v,
    fun i v => W.proper i _ v⟩
  · exact ((W.tubes.chart i).continuous.comp
      (continuous_const.prodMk continuous_id)).isClosedEmbedding
      fun _ _ h => (Prod.mk.inj ((W.tubes.chart i).injective h)).2
  rw [Set.disjoint_left]
  rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
  exact h (W.tubes.separate hv.symm)

theorem sphere_section (x : Round 4) :
    W.sphere x ∈ W.exterior ↔ x ∈ SphereLink.exterior L := by
  constructor
  · intro hx h
    obtain ⟨i,⟨z,v⟩,hz,rfl⟩ := mem_iUnion.mp h
    exact hx (mem_iUnion.mpr ⟨i,(⟨z,hz.1⟩,rim v),W.boundary i _ v⟩)
  intro hx h
  obtain ⟨i,⟨z,v⟩,he⟩ := mem_iUnion.mp h
  obtain ⟨w,rfl⟩ := (on_rim v).mpr ((W.proper i z v).mp ⟨x,he.symm⟩)
  rw [W.boundary] at he
  exact hx (mem_iUnion.mpr ⟨i,(z.val,w),⟨z.property,mem_univ _⟩,W.marked.injective he⟩)

def includeExterior : C(Outside L,↥W.exterior) :=
  ⟨fun z => ⟨W.sphere z.val,(W.sphere_section _).mpr z.property⟩,
    (W.sphere.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem embedded : IsEmbedding W.includeExterior :=
  IsEmbedding.of_comp W.includeExterior.continuous continuous_subtype_val
    (W.marked.isEmbedding.comp IsEmbedding.subtypeVal)

end Ambient

end Slicing

end Parafree.Pro.Homology.Transport

end

