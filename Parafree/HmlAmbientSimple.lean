module

public import Parafree.HmlCompressHandles

/-!
# The ambient space obtained by attaching handles is simply connected
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

variable {m : ℕ} {L : SphereLink m} {X : Type} [TopologicalSpace X] [T2Space X]

namespace Filling

variable (F : Filling L X)


open Routes

theorem overlap (i : Fin m) : IsPathConnected (range F.attach.left ∩ range (F.patch i)) := by
  let f : LoopSphere × D3 → F.Total := fun p => F.attach.right (foot (i,p))
  have he : range F.attach.left ∩ range (F.patch i) = range f := by
    ext y
    constructor
    · rintro ⟨h,⟨⟨z,v⟩,rfl⟩⟩
      obtain ⟨u,rfl⟩ := (on_rim z).mpr ((F.on_old (i,z,v)).mp h)
      exact ⟨(u,v),rfl⟩
    rintro ⟨⟨u,v⟩,rfl⟩
    exact ⟨⟨_,F.attach.glue (i,u,v)⟩,⟨(rim u,v),rfl⟩⟩
  rw [he]
  have := loop_connected
  have : ContractibleSpace D3 :=
    (convex_closedBall (0:Three) 1).contractibleSpace ⟨0,mem_closedBall_self zero_le_one⟩
  exact connected_range f (F.attach.emb_right.continuous.comp
    (foot_closed.continuous.comp (continuous_const.prodMk continuous_id)))

def enter : C(X,F.Total) := ⟨F.attach.left,F.attach.emb_left.continuous⟩

theorem kills_old (o : Outside L) (h : Function.Surjective (FundamentalGroup.map F.edge o))
    (g : FundamentalGroup X (F.edge o)) : FundamentalGroup.map F.enter (F.edge o) g = 1 := by
  obtain ⟨v,rfl⟩ := h g
  have he : F.enter.comp F.edge = F.boundary.comp (valMap (SphereLink.exterior L)) :=
    ContinuousMap.ext fun z => (F.boundary_on_outside z).symm
  have := round_simple 2
  have hz : FundamentalGroup.map (valMap (SphereLink.exterior L)) o v = 1 :=
    (simple_pi _ _).elim _ _
  have hw : FundamentalGroup.map (F.enter.comp F.edge) o v = 1 := by
    rw [he,pi_comp,MonoidHom.comp_apply,hz,map_one]
  rw [pi_comp] at hw
  exact hw

theorem simply_connected [PathConnectedSpace X] (o : Outside L)
    (h : Function.Surjective (FundamentalGroup.map F.edge o)) :
    SimplyConnectedSpace F.Total := by
  have : ContractibleSpace D2 :=
    (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨0,mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace D3 :=
    (convex_closedBall (0:Three) 1).contractibleSpace ⟨0,mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace (D2 × D3) := product_contractible
  refine compression (S := range F.attach.left) (T := fun i => range (F.patch i))
    (mem_range_self (F.edge o)) (connected_range _ F.attach.emb_left.continuous)
    (killed_image F.enter F.attach.emb_left.isEmbedding _ (F.kills_old o h))
    (fun i => connected_range _ (F.patch_closed i).continuous) (fun i => ?_)
    F.overlap ?_ ?_ F.stretch F.start F.neighborhood
  · exact collapsed_image ⟨_,(F.patch_closed i).continuous⟩ (F.patch_closed i).isEmbedding
      (fun x g => by rw [(contractible_pi _ x).elim g 1,map_one])
  · rintro i j _ ⟨u,rfl⟩ ⟨v,he⟩
    exact (Prod.mk.inj (F.attach.right_inj he.symm)).1
  intro y
  rcases F.attach.cases y with h | ⟨⟨i,z,v⟩,rfl⟩
  · exact Or.inl h
  exact Or.inr ⟨i,(z,v),rfl⟩

end Filling

end Slicing

end Parafree.Pro.Homology.Transport

end

