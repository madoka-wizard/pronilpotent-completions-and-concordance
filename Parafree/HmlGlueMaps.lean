module

public import Parafree.HmlExteriorProjection

/-!
# Constructing maps and embeddings out of a closed adjunction
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval


namespace Gluing

variable {A B C Y : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace Y] (d : Gluing A B C)
    (f : A → Y) (g : B → Y) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ z, f (d.a z) = g (d.b z))

omit [TopologicalSpace Y] in
include he in
theorem respects (u v : A ⊕ B) (h : d.rel u v) :
    Sum.elim f g u = Sum.elim f g v := by
  rcases u with x|x <;> rcases v with y|y <;> simp only [Sum.elim_inl,Sum.elim_inr,rel] at *
  · exact congrArg f h
  · obtain ⟨z,rfl,rfl⟩ := h
    exact he z
  · obtain ⟨z,rfl,rfl⟩ := h
    exact (he z).symm
  exact congrArg g h

def desc (hf : Continuous f) (hg : Continuous g)
    (he : ∀ z, f (d.a z) = g (d.b z)) : C(d.Space,Y) :=
  ⟨Quotient.lift (s := d.setoid) (Sum.elim f g) (d.respects f g he),
    (hf.sumElim hg).quotient_lift _⟩

theorem desc_injective (hi : Function.Injective f) (hj : Function.Injective g)
    (hm : ∀ x y, f x = g y → ∃ z, d.a z = x ∧ d.b z = y) :
    Function.Injective (d.desc f g hf hg he) := by
  intro u v h
  rcases d.cases u with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases d.cases v with ⟨y,rfl⟩|⟨y,rfl⟩
  · exact congrArg d.left (hi h)
  · exact d.meet.mpr (hm x y h)
  · exact (d.meet.mpr (hm y x h.symm)).symm
  exact congrArg d.right (hj h)

theorem desc_surjective (hc : ∀ y, y ∈ range f ∨ y ∈ range g) :
    Function.Surjective (d.desc f g hf hg he) := by
  intro y
  rcases hc y with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact ⟨d.left x,rfl⟩
  exact ⟨d.right x,rfl⟩

theorem open_image {s : Set B} (hs : IsOpen s) (hn : ∀ c, d.b c ∉ s) :
    IsOpen (d.right '' s) := by
  have he : d.left ⁻¹' (d.right '' s) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨y,hy,he⟩
    obtain ⟨z,_,rfl⟩ := d.meet.mp he.symm
    exact hn _ hy
  rw [← isClosed_compl_iff,d.closed_iff,preimage_compl,preimage_compl,
    he,preimage_image_eq _ d.right_inj]
  exact ⟨isOpen_empty.isClosed_compl,hs.isClosed_compl⟩

end Gluing

end Parafree.Pro.Homology.Transport

end

