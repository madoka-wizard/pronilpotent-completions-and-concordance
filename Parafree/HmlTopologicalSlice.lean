module

public import Parafree.HmlBallPair

/-!
# The geometric topological statement in the actual closed Euclidean five-ball
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing


/-- A parametrized family of properly embedded three-disks with disjoint
open normal neighborhoods. On the sphere these are the given charts. -/
structure Slice {m : ℕ} (L : SphereLink m) where
  tubes : Framing (Fin m) D3 Filling.Small D5
  proper (i z v) : ‖(tubes.e i (z,v)).val‖ = 1 ↔ ‖v.val‖ = 1
  boundary (i) (z : Filling.Small) (v : Round 2) :
    tubes.e i (z,rim v) = rim (L.e i (z.val,v))

namespace Slice

variable {m : ℕ} {L : SphereLink m} (B : Slice L)

def disk (i : Fin m) (v : D3) := B.tubes.e i (Filling.zeroPoint,v)

theorem embedded (i : Fin m) : IsClosedEmbedding (B.disk i) :=
  ((B.tubes.chart i).continuous.comp (continuous_const.prodMk continuous_id)).isClosedEmbedding
    fun _ _ h => (Prod.mk.inj ((B.tubes.chart i).injective h)).2

theorem disjoint {i j : Fin m} (h : i ≠ j) :
    Disjoint (range (B.disk i)) (range (B.disk j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  exact h (B.tubes.separate he.symm)

theorem disk_boundary (i : Fin m) (v : Round 2) :
    B.disk i (rim v) = rim (SphereLink.component L i v) := B.boundary i Filling.zeroPoint v

theorem disk_proper (i : Fin m) (v : D3) : ‖(B.disk i v).val‖ = 1 ↔ ‖v.val‖ = 1 :=
  B.proper i _ v

def exterior : Set D5 := (⋃ i, range (B.tubes.e i))ᶜ

theorem sphere_section (x : Round 4) :
    rim x ∈ B.exterior ↔ x ∈ SphereLink.exterior L := by
  constructor
  · intro hx h
    obtain ⟨i,⟨z,v⟩,hz,rfl⟩ := mem_iUnion.mp h
    exact hx (mem_iUnion.mpr ⟨i,(⟨z,hz.1⟩,rim v),B.boundary i _ v⟩)
  intro hx h
  obtain ⟨i,⟨z,v⟩,he⟩ := mem_iUnion.mp h
  have hn : ‖(B.tubes.e i (z,v)).val‖ = 1 := he ▸ (show ‖(rim x).val‖ = 1 from skin_norm x)
  obtain ⟨w,rfl⟩ := (on_rim v).mpr ((B.proper i z v).mp hn)
  rw [B.boundary] at he
  exact hx (mem_iUnion.mpr ⟨i,(z.val,w),⟨z.property,mem_univ _⟩,rim_inj he⟩)

def includeExterior : C(Outside L,↥B.exterior) :=
  ⟨fun z => ⟨rim z.val,(B.sphere_section _).mpr z.property⟩,
    (rim_continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem include_embedded : IsEmbedding B.includeExterior := by
  apply IsEmbedding.of_comp B.includeExterior.continuous continuous_subtype_val
  exact (rim_continuous.isClosedEmbedding rim_inj).isEmbedding.comp IsEmbedding.subtypeVal

end Slice

def TopologicalConclusion {m : ℕ} (L : SphereLink m) (o : Outside L) : Prop :=
  ∃ B : Slice L, Projects B.includeExterior o ∧
    Function.Surjective (FundamentalGroup.map B.includeExterior o) ∧
    (FundamentalGroup.map B.includeExterior o).ker = Revised.residual (FundamentalGroup (Outside L) o) ∧
    Orr.Stages (FundamentalGroup.map B.includeExterior o)

end Slicing

end Parafree.Pro.Homology.Transport

end

