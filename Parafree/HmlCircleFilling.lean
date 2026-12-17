module

public import Parafree.HmlPeripheralPower

/-!
# Restoring the three-sphere by filling the actual boundary tori
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised Orr

namespace CircleLink

open Handle Slicing Metric

abbrev Torus := MeridianCircle × LoopSphere

variable {m : ℕ} (L : CircleLink m)

abbrev Exterior := ↥(L.outside planeRadii)

theorem compact : CompactSpace (Exterior L) :=
  isCompact_iff_compactSpace.mp (L.closed_outside planeRadii).isCompact

theorem path : PathConnectedSpace (Exterior L) :=
  isPathConnected_iff_pathConnectedSpace.mp (connected L)

def tubes (p : Fin m × MeridianCircle × D2) : Round 3 := L.e p.1 (p.2.2.val,p.2.1)

theorem tubes_closed : IsClosedEmbedding (tubes L) := by
  apply Continuous.isClosedEmbedding
  · apply continuous_prod_of_discrete_left.mpr
    exact fun i => (L.chart i).continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  rintro ⟨i,t,z⟩ ⟨j,u,w⟩ h
  change L.e i (z.val,t) = L.e j (w.val,u) at h
  obtain rfl := L.separate h
  obtain ⟨hz,ht⟩ := Prod.mk.inj ((L.chart _).injective h)
  exact Prod.ext rfl (Prod.ext ht (Subtype.ext hz))

theorem on_boundary (y : Fin m × MeridianCircle × D2) :
    tubes L y ∈ L.outside planeRadii ↔ ‖y.2.2.val‖ = 1 := by
  rw [tubes,L.in_outside]
  change y.2.2.val ∉ ball 0 1 ↔ _
  rw [mem_ball_zero_iff,not_lt]
  exact ⟨fun h => le_antisymm (mem_closedBall_zero_iff.mp y.2.2.property) h,fun h => h.ge⟩

def port (q : Fin m × Torus) : Exterior L :=
  ⟨tubes L (Attachment.edge q),(on_boundary L _).mpr (skin_norm q.2.2)⟩

def disks : Attachment m (Exterior L) MeridianCircle ℂ where
  attach := port L
  closed := by
    have he : IsClosedEmbedding (Attachment.edge (m := m) (T := MeridianCircle) (E := ℂ)) := by
      apply Continuous.isClosedEmbedding
      · exact continuous_fst.prodMk (continuous_snd.fst.prodMk
          (rim_continuous.comp continuous_snd.snd))
      exact fun _ _ h => Prod.ext (Prod.mk.inj h).1
        (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (rim_inj (Prod.mk.inj (Prod.mk.inj h).2).2))
    exact (((tubes_closed L).continuous.comp he.continuous).subtype_mk _).isClosedEmbedding
      (fun _ _ h => he.injective ((tubes_closed L).injective (congrArg Subtype.val h)))

def restore : C((disks L).Space, Round 3) :=
  (disks L).weld.desc Subtype.val (tubes L) continuous_subtype_val
    (tubes_closed L).continuous (fun _ => rfl)

theorem restored : Function.Bijective (restore L) := by
  constructor
  · apply Gluing.desc_injective _ _ _ _ _ _ Subtype.val_injective (tubes_closed L).injective
    rintro x ⟨i,t,z⟩ hx
    have h : tubes L (i,t,z) ∈ L.outside planeRadii := hx ▸ x.property
    obtain ⟨u,rfl⟩ := (on_rim z).mpr ((on_boundary L _).mp h)
    exact ⟨(i,t,u),Subtype.ext hx.symm,rfl⟩
  apply Gluing.desc_surjective
  intro x
  by_cases hx : x ∈ L.outside planeRadii
  · exact Or.inl ⟨⟨x,hx⟩,rfl⟩
  have ht : x ∈ ⋃ i, L.block planeRadii.hole i := not_not.mp hx
  obtain ⟨i,⟨z,v⟩,hz,rfl⟩ := mem_iUnion.mp ht
  exact Or.inr ⟨(i,v,⟨z,ball_subset_closedBall hz.1⟩),rfl⟩

def sphere_three : (disks L).Space ≃ₜ Round 3 := by
  have := compact L
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (restored L))
    (restore L).continuous

end CircleLink

end Parafree.Pro.Homology.Transport

end

