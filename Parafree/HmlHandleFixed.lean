module

public import Parafree.HmlHandleResidualCharts

/-!
# A fixed subspace and marked parallels throughout the replacements
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

namespace Handle

variable {K X : Type} [TopologicalSpace K] [TopologicalSpace X] {n : ℕ}

/-- Data retained between two cuts. The map b may include the boundary
and chosen parallel representatives of the attaching circles. -/
structure Placed (L : Family n X) (b : C(K,X)) (c : Fin n → C(LoopSphere,K))
    (w : Width × Round 3) : Prop where
  outside (k i) : b k ∈ U (single L i)
  marked (i) : b.comp (c i) = parallel (single L i) w

namespace Placed

variable {L : Family (n+1) X} {b : C(K,X)} {c : Fin (n+1) → C(LoopSphere,K)}
    {w : Width × Round 3} (P : Placed L b c w)

def restrict (P : Placed L b c w) : C(K,↥(U (firstChart L))) :=
  ⟨fun k => ⟨b k,P.outside k 0⟩,b.continuous.subtype_mk _⟩

theorem on_core : P.restrict.comp (c 0) = sectionCore (firstChart L) w :=
  ContinuousMap.ext fun z => Subtype.ext (DFunLike.congr_fun (P.marked 0) z)

variable [CompactSpace X] [T2Space X]

def after (P : Placed L b c w) : C(K,Result (firstChart L)) :=
  (seam (firstChart L)).enter.comp P.restrict

theorem embedded (hb : IsEmbedding b) : IsEmbedding P.after := by
  have h : IsEmbedding P.restrict :=
    IsEmbedding.of_comp P.restrict.continuous continuous_subtype_val hb
  exact (seam (firstChart L)).emb_left.isEmbedding.comp h

theorem tail : Placed (rest L) P.after (c ∘ Fin.succ) w := by
  constructor
  · intro k i h
    obtain ⟨t,z,hz,he⟩ := mem_iUnion.mp h
    have hv : liftChart L i z = P.restrict k := (seam (firstChart L)).left_inj he
    exact P.outside k i.succ (mem_iUnion.mpr ⟨(),z,hz,congrArg Subtype.val hv⟩)
  intro i
  apply ContinuousMap.ext
  intro y
  apply congrArg (seam (firstChart L)).left
  exact Subtype.ext (DFunLike.congr_fun (P.marked i.succ) y)

variable [ConnectedSpace X]

theorem step (hx : LocalBasis X) (o : K) (x : LoopSphere) (r : Path (c 0 x) o) :
    ∃ t : FundamentalGroup X (b o) →* FundamentalGroup (Result (firstChart L)) (P.after o),
      KillsExactly t {FundamentalGroup.map b o (loopClass (c 0) x (once x) r)} ∧
      t.comp (FundamentalGroup.map b o) = FundamentalGroup.map P.after o := by
  exact based_step (valMap (U (firstChart L))) (seam (firstChart L)).enter
    (sectionCore (firstChart L) w) x (once x) (circle_relative hx (firstChart L) w x)
    P.restrict (c 0) P.on_core r

end Placed

structure MarkedSpace (K : Type) [TopologicalSpace K] where
  space : Type
  [top : TopologicalSpace space]
  [compact : CompactSpace space]
  [hausdorff : T2Space space]
  [connected : ConnectedSpace space]
  basis : LocalBasis space
  mark : C(K,space)

attribute [instance] MarkedSpace.top MarkedSpace.compact MarkedSpace.hausdorff MarkedSpace.connected

namespace MarkedSpace

variable (M : MarkedSpace K) {w : Width × Round 3} {c : Fin (n+1) → C(LoopSphere,K)}
    {L : Family (n+1) M.space}

def next (P : Placed L M.mark c w) : MarkedSpace K where
  space := Result (firstChart L)
  compact := compact_result _
  hausdorff := separated_result _
  connected := by
    have := circle_connected M.basis (firstChart L)
    infer_instance
  basis := circle_basis_after M.basis _
  mark := P.after

end MarkedSpace

end Handle

end Parafree.Pro.Homology.Transport

end

