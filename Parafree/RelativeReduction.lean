module

public import Parafree.RelativeMinimal
import Lean.Elab.Tactic.Omega

/-!
# Lifting a solution after a single identification of vertices
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

variable {α : G ≃* G} {Y B : Finset G}

variable {D₀ : Subgroup G} {n : ℕ}

theorem combined_generators (h : Generates U W {x}) (b : Generates W V B) :
    Generates U V (insert x (B : Set G)) := by
  refine ⟨h.le.trans b.le,Set.insert_subset (b.le (h.mem rfl)) b.mem,?_⟩
  intro Z hZ hz
  have he := h.least hZ (Set.singleton_subset_iff.mpr (hz (Or.inl rfl)))
  exact b.least he (fun _ ht => hz (Or.inr ht))

theorem combine_extensions (h : Generates U W {x}) (b : Generates W (step α U) B)
    (hn : α x ∉ step α U)
    (he : Extends W (step α W) (insert (α x) (B : Set G))) :
    Extends U (step α U) (insert x (B : Set G)) := by
  intro D _ f z hf
  obtain ⟨r,hr,h₁,h₂⟩ := extension_back h (extension_tail h b hn he) D f z hf
  obtain ⟨k,hk,h₃,h₄⟩ := he D r z hr
  refine ⟨k,hk.restrict (step_mono h.le),fun t ht =>
    (h₃ _ (h.le ht)).trans (h₁ t ht),?_⟩
  rintro t (rfl|ht)
  · exact (h₃ _ (h.mem rfl)).trans (h₂ _ rfl)
  exact h₄ _ (Or.inr ht)

theorem reduce_one (hr : ResiduallyP G 2)
    (h : Generates U W {x}) (b : Generates W (step α U) B)
    (hu : U.FG) (hd : D₀ ≤ U) (hy : Generates U (step α U) Y)
    (hm : Optimum α D₀ Y.card) (hb : B.card < Y.card)
    (he : Extends W (step α W) (insert (α x) (B : Set G))) :
    Extends U (step α U) Y := by
  classical
  have : Group.FG (step α U) := (Group.fg_iff_subgroup_fg _).mpr (step_fg α hu)
  obtain ⟨_,_,_,_,hn⟩ := prefix_extensions h b hu hd hm hb
  have hg := combined_generators h b
  have hf : Generates U (step α U) (↑(insert x B : Finset G)) := by
    rw [Finset.coe_insert];exact hg
  have hlo := hm U hu hd _ hf
  have hhi := Finset.card_insert_le x B
  exact exchange hr hf hy (by omega) (by rw [Finset.coe_insert];exact combine_extensions h b hn he)

end Parafree.Coherence
