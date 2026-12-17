module

public import Parafree.HmlRelative
import Lean.Elab.Tactic.Omega

/-!
# Identifying the quotient model with the homotopy cofiber in mathlib
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Orr

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.homotopyCofiber

variable {A B C : Chains} (φ : A ⟶ B)

theorem prev : ∀ j, ∃ i, (ComplexShape.down ℕ).Rel i j := fun j => ⟨j+1,rfl⟩

abbrev lid (φ : A ⟶ B) := homotopyCofiber.inr φ

def edge : cap A ⟶ homotopyCofiber φ :=
  homotopyCofiber.desc (𝟙 A) (φ ≫ lid φ)
    ((Homotopy.ofEq (Category.id_comp _)).trans (inrCompHomotopy φ prev))

theorem base_edge : baseIn A ≫ edge φ = φ ≫ lid φ :=
  inr_desc _ _ _

theorem edge_face (i j : ℕ) (h : (ComplexShape.down ℕ).Rel j i) :
    inlX (𝟙 A) i j h ≫ (edge φ).f j = inlX φ i j h := by
  simp [edge,inrCompHomotopy_hom φ prev i j h]

theorem ext_lid {f g : homotopyCofiber φ ⟶ C} (h : lid φ ≫ f = lid φ ≫ g)
    (k : edge φ ≫ f = edge φ ≫ g) : f = g := by
  ext j : 1
  have he : inrX φ j ≫ f.f j = inrX φ j ≫ g.f j := congrArg (fun t => t.f j) h
  by_cases hj : (ComplexShape.down ℕ).Rel j ((ComplexShape.down ℕ).next j)
  · apply ext_from_X φ _ _ hj _ he
    rw [← edge_face,assoc,assoc]
    exact congrArg (fun t => inlX (𝟙 A) _ _ hj ≫ t.f j) k
  exact ext_from_X' φ _ hj he

def paste (u : B ⟶ C) (v : cap A ⟶ C) (h : φ ≫ u = baseIn A ≫ v) :
    homotopyCofiber φ ⟶ C :=
  homotopyCofiber.desc φ u ((Homotopy.ofEq (h.trans
    (by rw [Category.id_comp (baseIn A)]))).trans
      (((inrCompHomotopy (𝟙 A) prev).compRight v).trans (Homotopy.ofEq (zero_comp))))

theorem paste_right (u : B ⟶ C) (v : cap A ⟶ C) (h : φ ≫ u = baseIn A ≫ v) :
    lid φ ≫ paste φ u v h = u :=
  inr_desc _ _ _

theorem paste_left (u : B ⟶ C) (v : cap A ⟶ C) (h : φ ≫ u = baseIn A ≫ v) :
    edge φ ≫ paste φ u v h = v := by
  have hb : baseIn A ≫ edge φ ≫ paste φ u v h = baseIn A ≫ v := by
    rw [← assoc,base_edge,assoc,paste_right,h]
  ext j : 1
  have he : inrX (𝟙 A) j ≫ (edge φ ≫ paste φ u v h).f j =
      inrX (𝟙 A) j ≫ v.f j := congrArg (fun t => t.f j) hb
  by_cases hj : (ComplexShape.down ℕ).Rel j ((ComplexShape.down ℕ).next j)
  · apply ext_from_X (𝟙 A) _ _ hj _ he
    rw [comp_f,← assoc,edge_face]
    simp [paste,inrCompHomotopy_hom _ _ _ _ hj]
  exact ext_from_X' (𝟙 A) _ hj he

abbrev face : total A B ⟶ homotopyCofiber φ :=
  biprod.desc (lid φ) (-(edge φ))

theorem clears : graph φ ≫ face φ = 0 := by
  rw [graph,face,biprod.lift_desc,Preadditive.comp_neg,base_edge,add_neg_cancel]

abbrev side : B ⟶ cone φ := biprod.inl ≫ cokernel.π (graph φ)
abbrev floorMap : cap A ⟶ cone φ := -(biprod.inr ≫ cokernel.π (graph φ))

theorem glue : φ ≫ side φ = baseIn A ≫ floorMap φ := by
  rw [side,floorMap,Preadditive.comp_neg,← assoc,← assoc,eq_neg_iff_add_eq_zero]
  have hc := cokernel.condition (graph φ)
  simpa only [graph,biprod.lift_eq,Preadditive.add_comp] using hc

def identify : cone φ ≅ homotopyCofiber φ where
  hom := cokernel.desc (graph φ) (face φ) (clears φ)
  inv := paste φ (side φ) (floorMap φ) (glue φ)
  hom_inv_id := by
    rw [← cancel_epi (cokernel.π (graph φ)),← assoc,cokernel.π_desc,comp_id]
    apply biprod.hom_ext'
    · rw [← assoc,face,biprod.inl_desc,paste_right]
    · rw [← assoc,face,biprod.inr_desc,Preadditive.neg_comp,paste_left,floorMap,neg_neg]
  inv_hom_id := by
    apply ext_lid
    · rw [← assoc,paste_right,side,assoc,cokernel.π_desc,face,biprod.inl_desc,comp_id]
    · rw [← assoc,paste_left,floorMap,Preadditive.neg_comp,assoc,cokernel.π_desc,face,
        biprod.inr_desc,neg_neg,comp_id]

end Parafree.Pro.Homology.Orr
