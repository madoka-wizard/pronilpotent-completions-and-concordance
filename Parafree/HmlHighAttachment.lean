module

public import Parafree.HmlAttachmentFlat

/-!
# Extension over disks of dimension at least three with simply connected boundary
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

variable {G : Type} [Group G] {f : X → X → G}


variable [PathConnectedSpace T] [NormedSpace ℝ E] [SimplyConnectedSpace (Skin E)]
    [T2Space X]

theorem high (hf : Flat univ f) (ht : LocalBasis T) (he : LocalBasis (Skin E)) :
    ∃ w : d.Space → d.Space → G, Flat univ w ∧ ∀ x y, w (d.into x) (d.into y) = f x y := by
  apply d.extend_flat hf
  intro i
  obtain ⟨z⟩ := (inferInstance : Nonempty (Skin E))
  obtain ⟨u⟩ := (inferInstance : Nonempty T)
  let a : C(T × UnitDisk E,X) :=
    (d.wall i).comp ⟨fun p => (p.1,z),continuous_fst.prodMk continuous_const⟩
  let k : C(T × Skin E,T × Skin E) :=
    ⟨fun p => (p.1,z),continuous_fst.prodMk continuous_const⟩
  have hg := hf.pull a a.continuous (fun _ => mem_univ _)
  have hh := hf.pull (d.wall i) (d.wall i).continuous (fun _ => mem_univ _)
  have hw := hh.pull k k.continuous (fun _ => mem_univ _)
  have hp (p : Path (u,z) (u,z)) : hw.weight p = hh.weight p := by
    have heq : (p.map k.continuous).Homotopic p := by
      apply Path.Homotopic.Quotient.eq.mp
      apply (pi_fst (simple_pi (Skin E)) (u,z)).1
      rfl
    have hx : Travels (fun x y => f (d.wall i x) (d.wall i y)) (p.map k.continuous)
        (hw.weight p) := hw.follows p
    exact (hx.homotopy hh heq).unique (hh.follows _)
  obtain ⟨v,_,hv⟩ := hw.gauge_of_loops hh (ht.prod he).charts (u,z) hp
  exact ⟨_,v,hg,hv⟩

end Attachment

end Slicing

end Parafree.Pro.Homology.Transport

end

