module

public import Parafree.HmlLongitudeWeights

/-!
# Concordance preserves the normal winding of preferred longitudes
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Orr Multiplicative

namespace RoundConcordance

variable {m : ℕ} {β : Type} [DecidableEq β] {D : Diagram (Fin m)} {J : Diagram β}
    (C : RoundConcordance m) (e : β ≃ Fin m) {x : Fin m → TorusCollar m}
    (M : Peripheral D (C.boundary 0) C.tube.low x)
    (N : Peripheral J (C.boundary 1) C.tube.high (x ∘ e))

theorem compare (φ : D.presentation.GroupOf →* Turns) :
    ∃ ψ : J.presentation.GroupOf →* Turns, ∀ (i : β)
      (a : D.presentation.GroupOf) (b : J.presentation.GroupOf)
      (g : FundamentalGroup (TorusCollar m) (x (e i))),
      M.readAt (e i) a = FundamentalGroup.map C.tube.low (x (e i)) g →
      N.readAt i b = FundamentalGroup.map C.tube.high (x (e i)) g → φ a = ψ b := by
  have hd := C.end_topology C.low
  have : CompactSpace ↥(C.boundary 0) :=
    isCompact_iff_compactSpace.mp ((face_closed 0).inter C.tube.exterior).isCompact
  have := isPathConnected_iff_pathConnectedSpace.mp hd.1
  obtain ⟨s⟩ := hd.2.charts.short
  obtain ⟨f,hf,h⟩ := C.tube.lower.character s (φ.comp M.identify.symm.toMonoidHom)
  obtain ⟨θ,hθ⟩ := (hf.mono (show C.boundary 1 ⊆ C.U from inter_subset_right)).represents N.o
  refine ⟨θ.comp N.identify.toMonoidHom,fun i a b g ha hb => ?_⟩
  have he := C.tube.characters hf h hθ (M.route (e i)) (N.route i)
    (M.identify a) (N.identify b) g ha hb
  change φ (M.identify.symm (M.identify a)) = θ (N.identify b) at he
  rw [M.identify.symm_apply_apply] at he
  exact he

theorem linking (i j : β)
    (a : D.presentation.GroupOf) (b : J.presentation.GroupOf)
    (g : FundamentalGroup (TorusCollar m) (x (e j)))
    (ha : M.readAt (e j) a = FundamentalGroup.map C.tube.low (x (e j)) g)
    (hb : N.readAt j b = FundamentalGroup.map C.tube.high (x (e j)) g) :
    colour D (e i) a = colour J i b := by
  obtain ⟨ψ,hψ⟩ := C.compare e M N (colour D (e i))
  have he : ψ = colour J i := by
    apply colour_unique
    intro k
    have h := hψ k (D.presentation.m (FreeGroup.of (e k)))
      (J.presentation.m (FreeGroup.of k)) (TorusCollar.meridian (x (e k)))
      (M.meridian (e k)) (N.meridian k)
    simpa only [colour_meridian,e.injective.eq_iff] using h.symm
  rw [← he]
  exact hψ j a b g ha hb

theorem offset_eq (i : β) : M.offset (e i) = N.offset i := by
  have h := C.linking e M N i i _ _ (TorusCollar.parallel (x (e i)) (N.offset i))
    (M.change_parallel (e i) (N.offset i)) (N.parallel i)
  rw [colour_twist,colour_preferred] at h
  exact (sub_eq_zero.mp (congrArg toAdd h : N.offset i - M.offset (e i) = 0)).symm

theorem preferred (i : β) :
    N.readAt i (J.presentation.longitude i) =
      FundamentalGroup.map C.tube.high (x (e i))
        (TorusCollar.parallel (x (e i)) (M.offset (e i))) := by
  rw [C.offset_eq e M N i]
  exact N.parallel i

include C M N in
theorem linking_numbers (i j : β) :
    colour D (e i) (D.presentation.longitude (e j)) = colour J i (J.presentation.longitude j) :=
  C.linking e M N i j _ _ _ (M.parallel (e j)) (C.preferred e M N j)

end RoundConcordance

end Parafree.Pro.Homology.Transport

end

