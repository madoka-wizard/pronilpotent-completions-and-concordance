module

public import Parafree.HmlGluePair

/-!
# Van Kampen with a collar and a kernel formula for attaching maps
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X G H K : Type} [TopologicalSpace X] [Group G] [Group H] [Group K]
  {U V : Set X}

theorem descend {q : G →* H} (hq : Function.Surjective q) (φ : G →* K)
    (he : q.ker ≤ φ.ker) : ∃ t : H →* K, t.comp q = φ := by
  obtain ⟨l,hl⟩ := hq.hasRightInverse
  exact ⟨_,q.liftOfRightInverse_comp l hl ⟨φ,he⟩⟩

namespace Pieces

variable (o : ↥(U ∩ V)) [CompactSpace X] [T2Space X]

theorem uniq (h : Pieces U V)
    {φ ψ : FundamentalGroup X o.val →* G} (hu : φ.comp (j o) = ψ.comp (j o))
    (hv : φ.comp (r o) = ψ.comp (r o)) : φ = ψ := by
  have ha : U ∪ V = univ := eq_univ_of_forall fun x =>
    (h.cover x).imp mem_of_mem_nhds mem_of_mem_nhds
  have : PathConnectedSpace X := pathConnectedSpace_iff_univ.mpr
    (ha ▸ h.pathU.union h.pathV ⟨o.val,o.property⟩)
  obtain ⟨s⟩ := h.chartX.short
  let w := s.universal o.val
  let g (x y : X) := ψ (w x y)
  have hg : Flat univ g := (s.flat _).map ψ
  have hm {S : Set X} (hs : o.val ∈ S) (θ : FundamentalGroup X o.val →* G) :
      Represents S ⟨o.val,hs⟩ (θ.comp (FundamentalGroup.map (valMap S) ⟨o.val,hs⟩))
        (fun x y => θ (w x y)) := by
    refine ⟨((s.flat _).map θ).mono (subset_univ _),?_⟩
    intro p
    have ht := (s.travels _ (p.map (valMap S).continuous)).map θ
    erw [map_inv] at ht
    exact ht
  obtain ⟨a,ha,ha'⟩ := (hm o.property.1 φ).matching (hm o.property.1 ψ) hu h.pathU h.chartU
  obtain ⟨b,hb,hb'⟩ := (hm o.property.2 φ).matching (hm o.property.2 ψ) hv h.pathV h.chartV
  obtain ⟨c,hc,hc'⟩ := Gauge.glue hg h.cover h.pathW ha' hb' o.property (ha.trans hb.symm)
  have hz : c o.val = 1 := hc.trans ha
  refine MonoidHom.ext fun x => ?_
  obtain ⟨p,rfl⟩ := cls_surj x
  have ht := hc'.travel p.continuous (fun _ => mem_univ _) ((s.travels o.val p).map ψ)
  rw [p.source,p.target,hz,inv_one,one_mul,mul_one] at ht
  have he := ((s.travels o.val p).map φ).unique ht
  rw [map_inv,map_inv] at he
  exact inv_injective he

end Pieces

end Parafree.Pro.Homology.Transport

end

