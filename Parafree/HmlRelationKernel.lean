module

public import Parafree.HmlDiskRelations

/-!
# The quotient map on the fundamental group and preservation of a prescribed transport
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

namespace Relations

variable {n : ℕ} {A : Type} [TopologicalSpace A] [T2Space A] {o : A}
    (a : Fin n → Path o o)


theorem kills (i : Fin n) : FundamentalGroup.map (includeOld a) o (cls (a i)) = 1 := by
  obtain ⟨e,he⟩ := (cone_path a i).base_change
  apply e.injective
  change e (cls ((a i).map (includeOld a).continuous)) = _
  rw [he,map_one]
  let d := disks a
  let u : C(Wall,Unit × D2) := ⟨Attachment.side,Attachment.side_closed.continuous⟩
  have hh : d.into.comp (d.wall i) = (d.piece i).comp u :=
    ContinuousMap.ext fun z => d.weld.glue (i,z)
  change FundamentalGroup.map (d.into.comp (d.wall i)) base (cls circuit) = 1
  rw [hh,pi_comp,MonoidHom.comp_apply]
  have := contract_D2
  have : ContractibleSpace (Unit × D2) := product_contractible
  rw [(contractible_pi _ _).elim (FundamentalGroup.map u base _) 1,map_one]

theorem lift {G : Type} [Group G] {f : A → A → G} (hf : Flat univ f)
    (h : ∀ i, Travels f (a i) 1) :
    ∃ w : (disks a).Space → (disks a).Space → G, Flat univ w ∧
      ∀ x y, w (includeOld a x) (includeOld a y) = f x y := by
  have hh := hf.pull (Prod.fst : A × D2 → A) continuous_fst (fun _ => mem_univ _)
  suffices ∃ w, Flat univ w ∧ ∀ x y, w ((disks a).into x) ((disks a).into y) = f x.1 y.1 by
    obtain ⟨w,hw,he⟩ := this
    exact ⟨w,hw,fun x y => he (bottom x) (bottom y)⟩
  apply (disks a).extend_flat hh
  intro i
  have hv := hf.pull (follow (a i)) (follow (a i)).continuous (fun _ => mem_univ _)
  have ht : Travels (fun x y => f (follow (a i) x) (follow (a i) y)) circuit 1 := by
    have hc : Travels f (⇑(follow (a i)) ∘ circuit) 1 := by
      rw [show (⇑(follow (a i)) ∘ circuit) = a i from funext (along _)]
      exact h i
    exact hc
  obtain ⟨v,hv'⟩ := trivial_gauge hv ht
  exact ⟨1,v,Flat.one univ,hv'⟩

theorem connected [PathConnectedSpace A] : PathConnectedSpace (disks a).Space := by
  have := contract_D2
  let d := disks a
  have reach (x : d.Space) : ∃ y, Joined (d.into y) x := by
    rcases d.cover x with ⟨y,rfl⟩ | ⟨i,p,rfl⟩
    · exact ⟨y,Joined.refl _⟩
    refine ⟨d.wall i base,?_⟩
    rw [show d.into (d.wall i base) = d.piece i (Attachment.side base) from d.weld.glue _]
    exact (PathConnectedSpace.joined _ _).map (d.piece i).continuous
  refine ⟨⟨includeOld a o⟩,fun x y => ?_⟩
  obtain ⟨b,hb⟩ := reach x
  obtain ⟨c,hc⟩ := reach y
  exact hb.symm.trans (((PathConnectedSpace.joined b c).map d.into.continuous).trans hc)

end Relations

end Slicing

end Parafree.Pro.Homology.Transport

end

