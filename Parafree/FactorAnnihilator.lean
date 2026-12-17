module

public import Parafree.StrictCharacter
public import Parafree.AffineStep
import Lean.Elab.Tactic.Omega

/-!
# Annihilators distinguish nested retracts in a residually 2-finite group
-/

@[expose] public section

namespace Parafree.Coherence.Factor

universe u v w

variable {G : Type u} [Group G]

open Dehn.Extension

variable {U V J : Subgroup G} {D : Type u} [Group D] {S : Set G}
    {x y g : G} {q : G ⧸ J}

/-- The subgroups considered here need not be normal. -/
def ann (U B : Subgroup G) : Set (U →* Cp 2) :=
  {χ | ∀ b : U, b.val ∈ B → χ b = 1}

theorem ann_anti (hle : J ≤ V) : ann U V ⊆ ann U J :=
  fun _ h b hb => h b (hle hb)

theorem ann_strict (hr : ResiduallyP G 2)
    (hj : Retracts J U) (hv : Retracts V U) (hlt : J < V) :
    ann U V ⊂ ann U J := by
  obtain ⟨hl,j,hj⟩ := hj
  obtain ⟨hle,v,hv⟩ := hv
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hlt.2
  let r := (Subgroup.inclusion hlt.le).comp (j.comp (Subgroup.inclusion hle))
  have hfix (b : V) (hb : b ∈ J.subgroupOf V) : r b = b := by
    let a : J := ⟨b.val,hb⟩
    exact Subtype.ext (congrArg (fun y : J => y.val) (hj a))
  have hn : r ⟨x,hx⟩ ≠ ⟨x,hx⟩ := by
    intro he
    have hm : (r ⟨x,hx⟩).val ∈ J := (j ⟨x,hle hx⟩).property
    rw [he] at hm
    exact hx' hm
  obtain ⟨χ,hχ,hs⟩ := strict_character (Almost.on_subgroup hr V.subtype_injective) r hfix hn
  refine ⟨ann_anti hlt.le,fun h => ?_⟩
  have ha : χ.comp v ∈ ann U J := by
    intro a ha
    let b : V := ⟨a.val,hlt.le ha⟩
    have hh : v a = b := hv b
    rw [MonoidHom.comp_apply,hh]
    exact hχ (show b ∈ J.subgroupOf V from ha)
  obtain ⟨c,hc⟩ := exists_ne (1 : Cp 2)
  obtain ⟨b,rfl⟩ := hs c
  have he := h ha (Subgroup.inclusion hle b) b.property
  rw [MonoidHom.comp_apply,hv b] at he
  exact hc he

end Parafree.Coherence.Factor
