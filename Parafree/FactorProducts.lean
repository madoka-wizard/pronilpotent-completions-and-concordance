module

public import Parafree.CoherentBand
import Lean.Elab.Tactic.Omega

/-!
# Composition and translation of relative free extensions
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

variable {α : G ≃* G} {Y B : Finset G}

variable {D₀ : Subgroup G} {n : ℕ}


variable {T : Set G}

theorem Generates.compose (h : Generates U V S) (k : Generates V W T) :
    Generates U W (S ∪ T) := by
  refine ⟨h.le.trans k.le,Set.union_subset (fun _ hx => k.le (h.mem hx)) k.mem,?_⟩
  intro L hl hL
  exact k.least (h.least hl (fun _ hx => hL (Or.inl hx))) (fun _ hx => hL (Or.inr hx))

theorem Extends.compose (h : Extends U V S) (k : Extends V W T)
    (huv : U ≤ V) (hs : S ⊆ V) : Extends U W (S ∪ T) := by
  intro D _ f z hf
  obtain ⟨b,hb,h₁,h₂⟩ := h D f z hf
  obtain ⟨a,ha,h₃,h₄⟩ := k D b z hb
  refine ⟨a,ha,fun x hx => (h₃ x (huv hx)).trans (h₁ x hx),?_⟩
  rintro x (hx|hx)
  · exact (h₃ x (hs hx)).trans (h₂ x hx)
  exact h₄ _ hx

theorem Generates.translate (h : Generates U V S) (α : G ≃* G) :
    Generates (U.map α.toMonoidHom) (V.map α.toMonoidHom) (α '' S) := by
  refine ⟨Subgroup.map_mono h.le,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact Subgroup.mem_map.mpr ⟨x,h.mem hx,rfl⟩
  intro W hw hW
  apply Subgroup.map_le_iff_le_comap.mpr
  apply h.least (Subgroup.map_le_iff_le_comap.mp hw)
  exact fun _ hx => hW ⟨_,hx,rfl⟩

theorem Extends.translate (h : Extends U V S) (α : G ≃* G) :
    Extends (U.map α.toMonoidHom) (V.map α.toMonoidHom) (α '' S) := by
  intro D _ f z hf
  have hl : Law U (f ∘ α) := by
    intro x hx y hy
    simp only [Function.comp_apply,map_mul]
    exact hf _ (Subgroup.mem_map.mpr ⟨_,hx,rfl⟩) _ (Subgroup.mem_map.mpr ⟨_,hy,rfl⟩)
  obtain ⟨k,hk,h₁,h₂⟩ := h D (f ∘ α) (z ∘ α) hl
  refine ⟨k ∘ α.symm,?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨x,hx₀,rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨y,hy₀,rfl⟩ := Subgroup.mem_map.mp hy
    simp only [Function.comp_apply,MulEquiv.coe_toMonoidHom,map_mul,α.symm_apply_apply,hk x hx₀ y hy₀]
  · intro x hx
    obtain ⟨x,hx₀,rfl⟩ := Subgroup.mem_map.mp hx
    simpa using h₁ _ hx₀
  rintro _ ⟨x,hx,rfl⟩
  simpa using h₂ _ hx

end Parafree.Coherence
