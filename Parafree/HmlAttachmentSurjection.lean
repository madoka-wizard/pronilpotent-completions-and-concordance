module

public import Parafree.HmlDiskMotion

/-!
# Returning an arbitrary path in a product disk to its attaching sphere
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

variable {m : ℕ} {X T E : Type} [TopologicalSpace X] [TopologicalSpace T]
    [NormedAddCommGroup E]

namespace Attachment

variable [CompactSpace T] [T2Space T] [ProperSpace E] (d : Attachment m X T E)


open Routes Path.Homotopic.Quotient

variable [T2Space X] [NormedSpace ℝ E] [PathConnectedSpace (Skin E)]

omit [CompactSpace T] [T2Space T] [ProperSpace E] in
theorem slide {a b : T × UnitDisk E} (p : Path a b) (ha : ‖a.2.val‖ = 1)
    (hb : ‖b.2.val‖ = 1) :
    ∃ q : Path a b, (∀ t, ‖(q t).2.val‖ = 1) ∧ p.Homotopic q := by
  have : ContractibleSpace (UnitDisk E) :=
    (convex_closedBall (0:E) 1).contractibleSpace ⟨0,mem_closedBall_self zero_le_one⟩
  obtain ⟨u,hu⟩ := (on_rim a.2).mpr ha
  obtain ⟨v,hv⟩ := (on_rim b.2).mpr hb
  let w := PathConnectedSpace.somePath u v
  let k := (w.map rim_continuous).cast hu.symm hv.symm
  refine ⟨(p.map continuous_fst).prod k,fun t => skin_norm (w t),?_⟩
  apply Path.Homotopic.Quotient.eq.mp
  have he := Path.Homotopic.Quotient.eq.mpr
    (SimplyConnectedSpace.paths_homotopic (p.map continuous_snd) k)
  exact congrArg (Path.Homotopic.prod (Path.Homotopic.Quotient.mk (p.map continuous_fst))) he

theorem returns (i : Fin m) : Return (range d.into) (range (d.piece i)) := by
  intro x hx y hy p hp
  have hx' := hp 0
  have hy' := hp 1
  rw [p.source] at hx'
  rw [p.target] at hy'
  obtain ⟨a,rfl⟩ := hx'
  obtain ⟨b,rfl⟩ := hy'
  choose v hv using hp
  have hc : Continuous v := (d.piece_emb i).continuous_iff.mpr (by
    rw [show (⇑(d.piece i) ∘ v) = p from funext hv]
    exact p.continuous)
  let w : Path a b := ⟨⟨v,hc⟩,(d.piece_emb i).injective ((hv 0).trans p.source),
    (d.piece_emb i).injective ((hv 1).trans p.target)⟩
  obtain ⟨q,hq,he⟩ := slide w ((d.piece_inter _ _).mp hx) ((d.piece_inter _ _).mp hy)
  refine ⟨q.map (d.piece i).continuous,fun t => (d.piece_inter _ _).mpr (hq t),?_⟩
  rw [← show w.map (d.piece i).continuous = p from Path.ext (funext hv)]
  exact Path.Homotopic.Quotient.eq.mpr (he.map _)

theorem onto [PathConnectedSpace X] [PathConnectedSpace T] (a : X) :
    Function.Surjective (FundamentalGroup.map d.into a) := by
  have : ContractibleSpace (UnitDisk E) :=
    (convex_closedBall (0:E) 1).contractibleSpace ⟨0,mem_closedBall_self zero_le_one⟩
  apply onto_of_return d.into d.weld.emb_left.isEmbedding a
  apply loop_to_center (mem_range_self a) (connected_range _ d.into.continuous)
    (fun i => connected_range _ (d.piece i).continuous) d.returns _ d.unique
    d.cover d.motion d.start (fun _ => rfl) d.moves
  intro i
  obtain ⟨u⟩ := (inferInstance : Nonempty (Skin E))
  obtain ⟨v⟩ := (inferInstance : Nonempty T)
  exact ⟨_,⟨_,d.weld.glue (i,v,u)⟩,⟨(v,rim u),rfl⟩⟩

end Attachment

end Slicing

end Parafree.Pro.Homology.Transport

end

