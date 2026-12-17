module

public import Parafree.HmlCocoreTransfer

/-!
# The exterior quotient at every base point and precomposition of the retained marking
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval


open Revised Handle

variable {K X A : Type} [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace A]

theorem Projects.at_path {f : C(K,X)} {o y : K} (h : Projects f o)
    (p : Path o y) : Projects f y := by
  obtain ⟨hs,hk,_⟩ := h.data
  have hv : Function.Surjective (FundamentalGroup.map f y) := by
    intro z
    obtain ⟨v,rfl⟩ := (shift (p.map f.continuous)).surjective z
    obtain ⟨u,rfl⟩ := hs v
    exact ⟨shift p u,(natural f p u).symm⟩
  have he : (FundamentalGroup.map f y).ker = Revised.residual (FundamentalGroup K y) := by
    ext z
    obtain ⟨v,rfl⟩ := (shift p).surjective z
    rw [MonoidHom.mem_ker,← natural,← residual_equiv,← hk,MonoidHom.mem_ker]
    exact map_eq_one_iff _ (shift (p.map f.continuous)).injective
  have ht : KillsExactly (FundamentalGroup.map f y)
      (↑(Revised.residual (FundamentalGroup K y)) : Set _) :=
    ⟨hv,he.trans (Subgroup.normalClosure_eq_self _).symm⟩
  apply ht.identify (q := reduceGroup _)
  · exact QuotientGroup.mk'_surjective _
  rw [Subgroup.normalClosure_eq_self]
  exact (QuotientGroup.ker_mk' _).symm

theorem LocalBasis.path [ConnectedSpace X] (h : LocalBasis X) : PathConnectedSpace X := by
  have hh (x : X) : ∃ V ∈ 𝓝 x, IsPathConnected V := by
    obtain ⟨V,hV,_,hv⟩ := h.charts.paths x univ univ_mem
    exact ⟨V,hV,hv⟩
  refine ⟨inferInstance,fun x y => ?_⟩
  let S := {z | Joined x z}
  have hc : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      obtain ⟨V,hV,hv⟩ := hh t
      exact mem_of_superset hV fun z hz h' => ht (Joined.trans h'
        (hv.joinedIn z hz t (mem_of_mem_nhds hV)).joined)
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨V,hV,hv⟩ := hh t
    exact mem_of_superset hV fun z hz =>
      Joined.trans ht (hv.joinedIn t (mem_of_mem_nhds hV) z hz).joined
  exact show y ∈ S from hc.eq_univ ⟨x,Joined.refl _⟩ ▸ mem_univ _

theorem Handle.SphereTrace.precomposed {M N : MarkedSpace K}
    (h : SphereTrace M N) (hb : IsEmbedding M.mark)
    (b : C(A,K)) (o : A) (hp : Projects (M.mark.comp b) o) :
    IsEmbedding N.mark ∧ Projects (N.mark.comp b) o := by
  obtain ⟨hi,e,he⟩ := h.relative hb (b o)
  refine ⟨hi,hp.transfer _ e (MonoidHom.ext fun g => ?_)⟩
  have ht := DFunLike.congr_fun he (FundamentalGroup.map b o g)
  obtain ⟨p,rfl⟩ := cls_surj g
  exact ht

end Parafree.Pro.Homology.Transport

end

