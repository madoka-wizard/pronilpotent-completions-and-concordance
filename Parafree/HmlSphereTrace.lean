module

public import Parafree.HmlMoveBase

/-!
# Finite sequences of embedded sphere surgeries, relative to a retained subspace
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval


namespace Handle

variable {K : Type} [TopologicalSpace K]

structure SphereCut (M : MarkedSpace K) where
  chart : Chart Three Three M.space
  away (z : K) : M.mark z ∈ U chart

namespace SphereCut

variable {M : MarkedSpace K} (s : SphereCut M)

def fixed : C(K,↥(U s.chart)) :=
  ⟨fun z => ⟨M.mark z,s.away z⟩,M.mark.continuous.subtype_mk _⟩

local instance : SimplyConnectedSpace (Skin Three) := round_simple 0

def output : MarkedSpace K where
  space := Result s.chart
  compact := compact_result _
  hausdorff := separated_result _
  connected := by
    have := result_path s.chart M.basis (round_basis 1) (round_basis 1)
    infer_instance
  basis := result_basis s.chart M.basis (round_basis 1) (round_basis 1)
  mark := (seam s.chart).enter.comp s.fixed

theorem preserved (h : IsEmbedding M.mark) : IsEmbedding s.output.mark :=
  (seam s.chart).emb_left.isEmbedding.comp
    (IsEmbedding.of_comp s.fixed.continuous continuous_subtype_val h)

theorem preserves_pi (z : K) :
    ∃ e : FundamentalGroup M.space (M.mark z) ≃* FundamentalGroup s.output.space (s.output.mark z),
      e.toMonoidHom.comp (FundamentalGroup.map M.mark z) =
        FundamentalGroup.map s.output.mark z := by
  obtain ⟨e,he⟩ := sphere_at M.basis s.chart (s.fixed z)
  refine ⟨e,MonoidHom.ext fun g => ?_⟩
  have ht := DFunLike.congr_fun he (FundamentalGroup.map s.fixed z g)
  obtain ⟨p,rfl⟩ := cls_surj g
  exact ht

end SphereCut

/-- Each subsequent sphere is embedded in the current quotient, and need
only miss the retained space. This includes the empty sequence. -/
inductive SphereTrace (M : MarkedSpace K) : MarkedSpace K → Prop
  | start : SphereTrace M M
  | next {N : MarkedSpace K} : SphereTrace M N → (s : SphereCut N) → SphereTrace M s.output

theorem SphereTrace.relative {M N : MarkedSpace K} (h : SphereTrace M N)
    (hb : IsEmbedding M.mark) (z : K) :
    IsEmbedding N.mark ∧
    ∃ e : FundamentalGroup M.space (M.mark z) ≃* FundamentalGroup N.space (N.mark z),
      e.toMonoidHom.comp (FundamentalGroup.map M.mark z) =
        FundamentalGroup.map N.mark z := by
  induction h with
  | start => exact ⟨hb,MulEquiv.refl _,rfl⟩
  | next h s ih =>
    obtain ⟨hi,e,he⟩ := ih
    obtain ⟨t,ht⟩ := s.preserves_pi z
    refine ⟨s.preserved hi,e.trans t,MonoidHom.ext fun g => ?_⟩
    exact (congrArg t (DFunLike.congr_fun he g)).trans (DFunLike.congr_fun ht g)

end Handle

end Parafree.Pro.Homology.Transport

end

