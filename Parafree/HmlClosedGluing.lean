module

public import Parafree.HmlFramedMilnor

/-!
# The quotient obtained by identifying two closed embedded copies of a space
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

structure Gluing (A B C : Type) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] where
  a : C → A
  b : C → B
  ha : IsClosedEmbedding a
  hb : IsClosedEmbedding b

namespace Gluing

variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (d : Gluing A B C)

def rel : A ⊕ B → A ⊕ B → Prop
  | .inl x, .inl y => x = y
  | .inr x, .inr y => x = y
  | .inl x, .inr y => ∃ z, d.a z = x ∧ d.b z = y
  | .inr x, .inl y => ∃ z, d.a z = y ∧ d.b z = x

def setoid : Setoid (A ⊕ B) where
  r := d.rel
  iseqv := by
    constructor
    · rintro (x|x) <;> exact Eq.refl x
    · rintro (x|x) (y|y) h <;> simp only [rel] at h ⊢ <;> first | exact h.symm | exact h
    rintro (x|x) (y|y) (w|w) h k <;> simp only [rel] at h k ⊢
    · exact h.trans k
    · exact h.symm ▸ k
    · obtain ⟨u,rfl,rfl⟩ := h
      obtain ⟨v,rfl,hv⟩ := k
      rw [d.hb.injective hv]
    · exact k ▸ h
    · exact k ▸ h
    · obtain ⟨u,rfl,rfl⟩ := h
      obtain ⟨v,hv,rfl⟩ := k
      rw [d.ha.injective hv]
    · exact h.symm ▸ k
    exact h.trans k

abbrev Space := Quotient d.setoid

def left (x : A) : d.Space := Quotient.mk d.setoid (.inl x)
def right (x : B) : d.Space := Quotient.mk d.setoid (.inr x)

theorem left_inj : Function.Injective d.left := fun _ _ h => Quotient.exact h
theorem right_inj : Function.Injective d.right := fun _ _ h => Quotient.exact h

theorem meet {x : A} {y : B} : d.left x = d.right y ↔ ∃ z, d.a z = x ∧ d.b z = y :=
  Quotient.eq

theorem glue (z : C) : d.left (d.a z) = d.right (d.b z) := d.meet.mpr ⟨z,rfl,rfl⟩

theorem cases (x : d.Space) : x ∈ range d.left ∨ x ∈ range d.right := by
  induction x using Quotient.inductionOn with
  | _ t =>
    rcases t with y | y
    · exact Or.inl (mem_range_self y)
    exact Or.inr (mem_range_self y)

theorem closed_iff (s : Set d.Space) :
    IsClosed s ↔ IsClosed (d.left ⁻¹' s) ∧ IsClosed (d.right ⁻¹' s) := by
  let q := Quotient.mk d.setoid
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  exact ((isQuotientMap_iff_isClosed.mp hq).2 s).trans isClosed_sum_iff

theorem emb_left : IsClosedEmbedding d.left := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (f := d.left) (continuous_quotient_mk'.comp continuous_inl) d.left_inj
  intro s hs
  have he : d.right ⁻¹' (d.left '' s) = d.b '' (d.a ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨z,rfl,rfl⟩ := d.meet.mp h
      exact ⟨z,hx,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨d.a z,hz,d.glue z⟩
  rw [d.closed_iff,preimage_image_eq _ d.left_inj,he]
  exact ⟨hs,d.hb.isClosedMap _ (hs.preimage d.ha.continuous)⟩

theorem emb_right : IsClosedEmbedding d.right := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (f := d.right) (continuous_quotient_mk'.comp continuous_inr) d.right_inj
  intro s hs
  have he : d.left ⁻¹' (d.right '' s) = d.a '' (d.b ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨z,rfl,rfl⟩ := d.meet.mp h.symm
      exact ⟨z,hy,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨d.b z,hz,(d.glue z).symm⟩
  rw [d.closed_iff,preimage_image_eq _ d.right_inj,he]
  exact ⟨d.ha.isClosedMap _ (hs.preimage d.hb.continuous),hs⟩

theorem hausdorff [T2Space A] [T2Space B] : T2Space d.Space := by
  apply t2_iff_isClosed_diagonal.mpr
  have he : diagonal d.Space = Prod.map d.left d.left '' diagonal A ∪
      Prod.map d.right d.right '' diagonal B := by
    ext ⟨x,y⟩
    constructor
    · intro h
      change x = y at h
      subst y
      rcases d.cases x with ⟨u,rfl⟩ | ⟨v,rfl⟩
      · exact Or.inl ⟨(u,u),rfl,rfl⟩
      exact Or.inr ⟨(v,v),rfl,rfl⟩
    rintro (⟨⟨u,v⟩,h,h'⟩ | ⟨⟨u,v⟩,h,h'⟩) <;>
      change u = v at h <;> subst v <;> exact h' ▸ (show _ ∈ diagonal d.Space from rfl)
  rw [he]
  exact ((d.emb_left.prodMap d.emb_left).isClosedMap _ isClosed_diagonal).union
    ((d.emb_right.prodMap d.emb_right).isClosedMap _ isClosed_diagonal)

end Gluing

end Parafree.Pro.Homology.Transport

end

