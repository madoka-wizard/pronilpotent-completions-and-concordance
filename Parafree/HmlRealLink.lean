module

public import Parafree.HmlTube

/-!
# Theorem F(i), from a marked topological concordance to vanishing

Work in I × Y with an arbitrary compact Hausdorff Y. A single family
of peripheral loops in the collar coordinates supplies both boundary
families. Neither the homology of the concordance exterior nor the
effect of its inclusions on fundamental groups is a hypothesis.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval Orr

variable {Y F : Type} [TopologicalSpace Y] [TopologicalSpace F]
    {U V : Set (I × Y)} {α β : Type} [LinearOrder α] [LinearOrder β]

namespace Tube

def edgeMap (T : Tube U V F) (a : I) (ha : ∀ z, (T.collar z).val.1 = a ↔ z.1 = a) :
    C(F,↥(face Y a ∩ U)) where
  toFun x := ⟨(T.collar (a,x)).val,(ha _).mpr rfl,(T.collar (a,x)).property.1⟩
  continuous_toFun := (continuous_subtype_val.comp (T.collar.continuous.comp
    (continuous_const.prodMk continuous_id))).subtype_mk _

def low (T : Tube U V F) := T.edgeMap 0 T.bottom

def high (T : Tube U V F) := T.edgeMap 1 T.top

/-- The free homotopy is constructed in the exterior itself. -/
theorem annulus (T : Tube U V F) {x : F} (p : Path x x) :
    Annulus (((p.map T.low.continuous).map (endMap (face Y 0) U).continuous))
      (((p.map T.high.continuous).map (endMap (face Y 1) U).continuous)) := by
  let f : C(I × I,↥U) := ⟨fun z => inclusion inter_subset_left (T.collar (z.1,p z.2)),
    (continuous_inclusion inter_subset_left).comp (T.collar.continuous.comp
      (continuous_fst.prodMk (p.continuous.comp continuous_snd)))⟩
  refine ⟨⟨f,fun _ => rfl,fun _ => rfl⟩,fun t => ?_⟩
  change inclusion inter_subset_left (T.collar (t,p 0)) = inclusion inter_subset_left (T.collar (t,p 1))
  rw [p.source,p.target]

end Tube

/-- A presentation of an end with preferred peripheral classes.
All comparisons with the group of a diagram take place on the end.
The paths account for arbitrary choices of basing. -/
structure Presented (D : Diagram α) (S : Set (I × Y)) (j : C(F,↥S))
    {x : α → F} (p : ∀ i, Path (x i) (x i)) where
  connected : IsPathConnected S
  charts : Charts ↥S
  o : ↥S
  identify : D.presentation.GroupOf ≃* FundamentalGroup ↥S o
  basing (i : α) : Path o (j (x i))
  longitude (i : α) : FundamentalGroup.fundamentalGroupMulEquivOfPath (basing i)
    (identify (D.presentation.longitude i)) = cls ((p i).map j.continuous)

variable [CompactSpace Y] [T2Space Y]

theorem Presented.read {D : Diagram α} {a : I} {j : C(F,↥(face Y a ∩ U))}
    {x : α → F} {p : ∀ i, Path (x i) (x i)}
    (M : Presented D (face Y a ∩ U) j p) (h : Cylinder U V (face Y a)) (i : α) :
    D.presentation.longitude i ∈ Revised.residual _ ↔
    cls (((p i).map j.continuous).map (endMap (face Y a) U).continuous) ∈ Revised.residual _ := by
  let : CompactSpace ↥(face Y a ∩ U) :=
    isCompact_iff_compactSpace.mp ((face_closed a).inter h.closed).isCompact
  let : PathConnectedSpace ↥(face Y a ∩ U) := isPathConnected_iff_pathConnectedSpace.mp M.connected
  obtain ⟨s⟩ := M.charts.short
  rw [residual_equiv M.identify,
    residual_equiv (FundamentalGroup.fundamentalGroupMulEquivOfPath (M.basing i)),
    M.longitude,h.residual_pi _ s]
  rfl

variable [Finite α] [Finite β]

/-- The simultaneous vanishing of all the Milnor numbers is invariant
under a concordance with these peripheral coordinates. -/
theorem concordance {D : Diagram α} {E : Diagram β} (T : Tube U V F)
    (e : β ≃ α) {x : α → F} (p : ∀ i, Path (x i) (x i))
    (M : Presented D (face Y 0 ∩ U) T.low p)
    (N : Presented E (face Y 1 ∩ U) T.high (x := x ∘ e) (fun i => p (e i))) :
    D.presentation.Vanishing ↔ E.presentation.Vanishing := by
  rw [D.presentation.vanishing_iff,E.presentation.vanishing_iff]
  have he (i : β) : D.presentation.longitude (e i) ∈ Revised.residual _ ↔
      E.presentation.longitude i ∈ Revised.residual _ := by
    rw [M.read T.lower,N.read T.upper]
    exact (T.annulus (p (e i))).residual
  constructor
  · exact fun h i => (he i).mp (h _)
  intro h j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact (he i).mpr (h i)

theorem theoremF_i_of_topological_sublink {m n : ℕ}
    (D : Diagram (Fin m)) (J : Diagram (Fin n)) (P : Fin n → Prop) [DecidablePred P]
    (hJ : J.HomologyBoundary) (T : Tube U V F) (e : Subtype P ≃ Fin m)
    {x : Fin m → F} (p : ∀ i, Path (x i) (x i))
    (M : Presented D (face Y 0 ∩ U) T.low p)
    (N : Presented (J.sublink P) (face Y 1 ∩ U) T.high (x := x ∘ e) (fun i => p (e i))) :
    D.decideMilnor = true ∧ ∃ h : D.presentation.Vanishing,
      D.presentation.universalClass h = 0 := by
  have h := (concordance T e p M N).mpr (J.sublink_vanishing P (J.boundary_vanishing hJ))
  exact ⟨D.decideMilnor_spec.mpr h,h,D.universal_orr h⟩

end Parafree.Pro.Homology.Transport

end

