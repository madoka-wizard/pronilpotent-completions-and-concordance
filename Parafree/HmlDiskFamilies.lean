module

public import Parafree.HmlCompressionSurjective

/-!
# Attachment of finite families of products along their sphere boundaries
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

variable {m : ℕ} {X T E : Type} [TopologicalSpace X] [TopologicalSpace T]
    [NormedAddCommGroup E]


structure Attachment (m : ℕ) (X T E : Type) [TopologicalSpace X] [TopologicalSpace T]
    [NormedAddCommGroup E] where
  attach : Fin m × T × Skin E → X
  closed : IsClosedEmbedding attach

namespace Attachment

variable [CompactSpace T] [T2Space T] [ProperSpace E] (d : Attachment m X T E)

def edge (z : Fin m × T × Skin E) : Fin m × T × UnitDisk E := (z.1,z.2.1,rim z.2.2)

def weld : Gluing X (Fin m × T × UnitDisk E) (Fin m × T × Skin E) where
  a := d.attach
  ha := d.closed
  b := edge
  hb := by
    apply Continuous.isClosedEmbedding
    · exact continuous_fst.prodMk (continuous_snd.fst.prodMk
        (rim_continuous.comp continuous_snd.snd))
    exact fun _ _ h => Prod.ext (Prod.mk.inj h).1
      (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (rim_inj (Prod.mk.inj (Prod.mk.inj h).2).2))

abbrev Space := d.weld.Space

def into : C(X,d.Space) := ⟨d.weld.left,d.weld.emb_left.continuous⟩

def piece (i : Fin m) : C(T × UnitDisk E,d.Space) :=
  ⟨fun p => d.weld.right (i,p),d.weld.emb_right.continuous.comp
    (continuous_const.prodMk continuous_id)⟩

def wall (i : Fin m) : C(T × Skin E,X) :=
  ⟨fun p => d.attach (i,p),d.closed.continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem piece_emb [T2Space X] (i : Fin m) : IsEmbedding (d.piece i) := by
  have := d.weld.hausdorff
  exact ((d.piece i).continuous.isClosedEmbedding fun _ _ he =>
    (Prod.mk.inj (d.weld.right_inj he)).2).isEmbedding

theorem piece_inter (i : Fin m) (p : T × UnitDisk E) :
    d.piece i p ∈ range d.into ↔ ‖p.2.val‖ = 1 := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨z,_,he⟩ := d.weld.meet.mp hx
    exact (on_rim p.2).mp ⟨z.2.2,(Prod.mk.inj (Prod.mk.inj he).2).2⟩
  rcases p with ⟨u,v⟩
  intro h
  obtain ⟨z,rfl⟩ := (on_rim v).mpr h
  exact ⟨_,d.weld.glue (i,u,z)⟩

theorem cover (x : d.Space) : x ∈ range d.into ∨ ∃ i, x ∈ range (d.piece i) := by
  rcases d.weld.cases x with h | ⟨⟨i,z⟩,rfl⟩
  · exact Or.inl h
  exact Or.inr ⟨i,z,rfl⟩

theorem unique (i j : Fin m) (x : d.Space)
    (hi : x ∈ range (d.piece i)) (hj : x ∈ range (d.piece j)) : i = j := by
  obtain ⟨u,rfl⟩ := hi
  obtain ⟨v,he⟩ := hj
  exact (Prod.mk.inj (d.weld.right_inj he.symm)).1

end Attachment

end Slicing

end Parafree.Pro.Homology.Transport

end

