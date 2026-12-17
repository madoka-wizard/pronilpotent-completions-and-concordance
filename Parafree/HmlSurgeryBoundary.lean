module

public import Parafree.HmlHandleKernel

/-!
# The boundary homomorphism of a constructed sequence of topological surgeries
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

namespace Handle

open Revised

variable {X D : Type} [TopologicalSpace X] [TopologicalSpace D] {n : ℕ}
    (L : Family n X) (b : C(D,X)) (h : ∀ d, b d ∈ region L)

def restrictToRegion (h : ∀ d, b d ∈ region L) : C(D,↥(region L)) :=
  ⟨fun d => ⟨b d,h d⟩,b.continuous.subtype_mk _⟩

variable [CompactSpace X] [T2Space X] [ConnectedSpace X] (hx : LocalBasis X)
    (w : Width × Round 3)

def boundaryMap (h : ∀ d, b d ∈ region L) (hx : LocalBasis X) (w : Width × Round 3) : C(D,(operated L hx w).space) :=
  (operated L hx w).mark.comp (restrictToRegion L b h)

theorem boundary_embedded (hb : IsEmbedding b) : IsEmbedding (boundaryMap L b h hx w) :=
  (retains L hx w).comp (IsEmbedding.of_comp (restrictToRegion L b h).continuous
    continuous_subtype_val hb)

theorem boundary_exact (z : D) (x : LoopSphere) (p : Path x x) (hp : cls p = once x)
    (a : Fin n → Path (b z) (b z)) (ha : Realizes L a p) :
    let B := boundaryMap L b h hx w
    ∃ t : FundamentalGroup X (b z) →* FundamentalGroup (operated L hx w).space (B z),
      KillsExactly t (range (cls ∘ a)) ∧
      t.comp (FundamentalGroup.map b z) = FundamentalGroup.map B z := by
  let m := restrictToRegion L b h
  obtain ⟨t,ht,he⟩ := computed L (m z) w x p a hx hp ha
  refine ⟨t,ht,MonoidHom.ext fun g => ?_⟩
  have he' := DFunLike.congr_fun he (FundamentalGroup.map m z g)
  obtain ⟨v,rfl⟩ := cls_surj g
  exact he'

set_option maxHeartbeats 900000 in
theorem quotient_boundary (z : D) (x : LoopSphere) (p : Path x x) (hp : cls p = once x)
    (a : Fin n → Path (b z) (b z)) (ha : Realizes L a p)
    (q : FundamentalGroup X (b z) →* red (FundamentalGroup D z))
    (hq : q.comp (FundamentalGroup.map b z) = reduceGroup _)
    (hk : Subgroup.normalClosure (range (cls ∘ a)) = q.ker) :
    let j := FundamentalGroup.map (boundaryMap L b h hx w) z
    (∃ e : FundamentalGroup _ (boundaryMap L b h hx w z) ≃* red (FundamentalGroup D z),
      e.toMonoidHom.comp j = reduceGroup _) ∧ Function.Surjective j ∧
      j.ker = Revised.residual (FundamentalGroup D z) ∧ Orr.Stages j := by
  obtain ⟨t,ht,he⟩ := boundary_exact L b h hx w z x p hp a ha
  have hs : Function.Surjective q := by
    intro y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Revised.residual (FundamentalGroup D z)) y
    exact ⟨FundamentalGroup.map b z g,DFunLike.congr_fun hq g⟩
  obtain ⟨e,hq'⟩ := ht.identify hs hk
  have hh : e.toMonoidHom.comp (FundamentalGroup.map (boundaryMap L b h hx w) z) =
      reduceGroup (FundamentalGroup D z) := by
    erw [← he,← MonoidHom.comp_assoc,hq',hq]
  let j := FundamentalGroup.map (boundaryMap L b h hx w) z
  exact SphereFilling.exterior_map j j e (MulEquiv.refl _) (MulEquiv.refl _)
    (DFunLike.congr_fun hh) (fun _ => rfl)

end Handle

end Parafree.Pro.Homology.Transport

end

