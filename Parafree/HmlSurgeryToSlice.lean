module

public import Parafree.HmlSlicingResult

/-!
# Theorem F(ii) from the initial bordism through both surgeries to the actual cocores
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing


open Revised

variable {m : ℕ} {L : SphereLink m} {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [PathConnectedSpace X] (F : Filling L X) (o : Outside L)
    (hx : LocalBasis X) {n : ℕ} (R : Family n X) (h : ∀ z, F.inc z ∈ region R)
    (w : Width × Round 3)

def firstStage (hx : LocalBasis X) (h : ∀ z, F.inc z ∈ region R)
    (w : Width × Round 3) : MarkedSpace (Zero L) :=
  remark (operated R hx w) (restrictToRegion R ⟨F.inc,F.emb.continuous⟩ h)

theorem firstStage_embedded : IsEmbedding (firstStage F R hx h w).mark :=
  boundary_embedded R ⟨F.inc,F.emb.continuous⟩ h hx w F.emb

set_option maxHeartbeats 1400000 in
/-- The only inputs to the loop selection are an embedding of zero
surgery, the initial space and its map to the quotient. For any
disjoint framed realization and any finite sequence of sphere surgeries
relative to that boundary, the ambient space and balls are constructed.
Only the conclusion about the standard five-ball uses recognition. -/
theorem theoremF_ii_surgery (q : FundamentalGroup X (F.edge o) →*
    red (FundamentalGroup (Outside L) o))
    (hq : q.comp (FundamentalGroup.map F.edge o) = reduceGroup _)
    (hx : LocalBasis X) :
    ∃ (k : ℕ) (a : Fin k → Path (F.edge o) (F.edge o)) (x : LoopSphere)
      (p : Path x x) (w : Width × Round 3),
      cls p = once x ∧ Subgroup.normalClosure (range (cls ∘ a)) = q.ker ∧
      ∀ (R : Family k X) (h : ∀ z, F.inc z ∈ region R), Realizes R a p →
        ∀ N : MarkedSpace (Zero L), SphereTrace (firstStage F R hx h w) N →
          ∃ he : IsEmbedding N.mark, Computed (L := L) (X := N.space) ⟨N.mark,he⟩ o := by
  obtain ⟨k,a,x,p,w,hp,hk,ht⟩ :=
    SphereLink.theoremF_ii_after_circles L o hx F.edge F.edge_embedding q hq
  refine ⟨k,a,x,p,w,hp,hk,fun R hr ha N s => ?_⟩
  have hi := ht R (fun d => hr (zeroIn d)) ha
  exact after_spheres s (firstStage_embedded F hx R hr w) hi.2.1

end Slicing

end Parafree.Pro.Homology.Transport

end

