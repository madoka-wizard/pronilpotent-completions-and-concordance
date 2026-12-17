module

public import Parafree.HmlSurgeryBoundary

/-!
# Theorem F(ii), the exact quotient on the boundary after framed topological surgeries
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised Handle

namespace SphereLink

variable {m : ℕ} (L : SphereLink m) (o : exterior L)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PathConnectedSpace X]

set_option maxHeartbeats 1000000 in
/-- Given the initial space over the quotient with an embedded marked
exterior, compute finitely many attaching classes. For any disjoint
open framings of representatives away from that exterior, construct
the modified space. The induced map of the actual retained embedding
is the original quotient under a target isomorphism. -/
theorem theoremF_ii_after_circles (hx : LocalBasis X) (b : C(↥(exterior L),X))
    (hb : IsEmbedding b)
    (q : FundamentalGroup X (b o) →* red (FundamentalGroup ↥(exterior L) o))
    (hq : q.comp (FundamentalGroup.map b o) = reduceGroup _) :
    ∃ (n : ℕ) (a : Fin n → Path (b o) (b o)) (x : LoopSphere) (p : Path x x)
      (w : Width × Round 3),
      cls p = once x ∧ Subgroup.normalClosure (range (cls ∘ a)) = q.ker ∧
      ∀ (F : Family n X) (h : ∀ d, b d ∈ region F), Realizes F a p →
        let B := boundaryMap F b h hx w
        let j := FundamentalGroup.map B o
        IsEmbedding B ∧
        (∃ e : FundamentalGroup (operated F hx w).space (B o) ≃*
            red (FundamentalGroup ↥(exterior L) o), e.toMonoidHom.comp j = reduceGroup _) ∧
        Function.Surjective j ∧ j.ker = Revised.residual (FundamentalGroup ↥(exterior L) o) ∧
        Orr.Stages j := by
  have : Group.IsFinitelyPresented (red (FundamentalGroup ↥(exterior L) o)) :=
    (fill L o).cochran.2.2.1
  have hs : Function.Surjective q := by
    intro y
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective
      (Revised.residual (FundamentalGroup ↥(exterior L) o)) y
    exact ⟨FundamentalGroup.map b o v,DFunLike.congr_fun hq v⟩
  obtain ⟨n,a,ha⟩ := enumerate_kernel (b o) hx q hs
  have := loop_connected
  have := round_path 2
  have := width_contractible
  obtain ⟨x⟩ := (inferInstance : Nonempty LoopSphere)
  obtain ⟨w⟩ := (inferInstance : Nonempty (Width × Round 3))
  obtain ⟨p,hp⟩ := cls_surj (once x)
  refine ⟨n,a,x,p,w,hp,ha,fun F h hv => ?_⟩
  exact ⟨boundary_embedded F b h hx w hb,
    quotient_boundary F b h hx w o x p hp a hv q hq ha⟩

end SphereLink

end Parafree.Pro.Homology.Transport

end

