module

public import Parafree.HmlNormalCoordinates

/-!
# The exterior package derived from disjoint open normal charts
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X S N B : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace N]
    [TopologicalSpace B] {m : ℕ}

namespace Framing

variable (f : Framing (Fin m) S N X) (r : Radii N)
    (e : ↥(r.disk \ r.hole) ≃ₜ MeridianCircle × B)

def polar (i : Fin m) :
    ↥(f.block r.disk i ∩ f.outside r) ≃ₜ MeridianCircle × (B × S) :=
  (f.rimHomeo r i).trans ((e.prodCongr (Homeomorph.refl S)).trans (Homeomorph.prodAssoc _ _ _))

variable [CompactSpace S] [T2Space X] [ConnectedSpace X] [SimplyConnectedSpace S]
    [SimplyConnectedSpace B]

def tubular (cap : Caps X) (hx : LocalBasis X) (hs : LocalBasis S)
    (hd : LocalBasis ↥r.disk) (hc : ContractibleSpace ↥r.disk)
    (hn : LocalBasis ↥(r.disk \ r.hole)) (angle : ↥(r.disk \ r.hole) ≃ₜ MeridianCircle × B) :
    Tubular (f.outside r) (f.total r) (B × S) m := by
  have : SimplyConnectedSpace (B × S) := product_simple
  have ht : SimplyConnectedSpace (↥r.disk × S) := product_simple
  have hp := f.local_outside r hx hs hn
  exact {
    caps := cap
    exterior := f.closed_outside r
    tubes := f.closed_total r
    cover := f.cover r
    path := (f.pieces r).exterior_path (f.cover r) hp.charts
      (fun i => path_rim (f.polar r angle i))
    charts := hp
    parts := f.pieces r
    closed := f.closed_block r.large
    localTube := fun i => (hd.prod hs).homeo (f.blockHomeo _ i)
    simple := fun i => simple_homeo (f.blockHomeo _ i)
    localRim := fun i => (hn.prod hs).homeo (f.rimHomeo r i)
    coord := f.polar r angle }

end Framing

end Parafree.Pro.Homology.Transport

end

