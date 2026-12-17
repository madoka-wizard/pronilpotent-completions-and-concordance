module

public import Parafree.FactorAnnihilator
import Lean.Elab.Tactic.Omega

/-!
# Recognizing a conjugate intersection by its annihilator
-/

@[expose] public section

namespace Parafree.Coherence.Factor

universe u v w

variable {G : Type u} [Group G]

open Dehn.Extension

variable {U V J : Subgroup G} {D : Type u} [Group D] {S : Set G}
    {x y g : G} {q : G ⧸ J}

theorem some_nontrivial (hn : U ≠ ⊥) : ∃ x ∈ U, x ≠ 1 := by
  by_contra! h
  exact hn ((Subgroup.eq_bot_iff_forall U).mpr h)

theorem character_exists (hr : ResiduallyP G 2) (hn : U ≠ ⊥) :
    ∃ χ : U →* Cp 2, Function.Surjective χ := by
  obtain ⟨x,hx,hx'⟩ := some_nontrivial hn
  let r : U →* U := 1
  have he : r ⟨x,hx⟩ ≠ ⟨x,hx⟩ := fun h => hx' (congrArg Subtype.val h.symm)
  obtain ⟨χ,_,hs⟩ := strict_character (Almost.on_subgroup hr U.subtype_injective)
    r (B := ⊥) (fun _ hb => (Subgroup.mem_bot.mp hb).symm) he
  exact ⟨χ,hs⟩

theorem marked_of_ann (hr : ResiduallyP G 2) (h : Generates U V S) (he : Extends U V S)
    {δ ε : G ≃* G} (hδ : U.map δ.toMonoidHom ≤ V)
    (hg : g ∈ V) (hε : ∀ x, ε x = g⁻¹ * δ x * g)
    (hn : core U δ ≠ ⊥) (ha : ann U (core U ε) ⊆ ann U (core U δ)) :
    Mark (J := U.map δ.toMonoidHom) U (g⁻¹ • start (U.map δ.toMonoidHom)) := by
  by_contra hm
  obtain ⟨χ,hs⟩ := character_exists hr hn
  let up : Cp 2 →* ULift.{u} (Cp 2) :=
    { toFun := ULift.up
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let down : ULift.{u} (Cp 2) →* Cp 2 :=
    { toFun := ULift.down
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  obtain ⟨f,hf,hf'⟩ := Law.extend (up.comp χ)
  obtain ⟨k,hk,h₁,h₂⟩ := extend_core h he hδ hf
  have hv : down.comp hk.hom ∈ ann U (core U ε) := by
    intro x hx
    have hh := (mem_core.mp hx).2
    rw [hε] at hh
    exact congrArg ULift.down (h₂ _ hg hm x.val x.property hh)
  obtain ⟨y,hy⟩ := exists_ne (1 : Cp 2)
  obtain ⟨x,rfl⟩ := hs y
  have h' : (k x.val).down = 1 := ha hv (Subgroup.inclusion core_le x) x.property
  rw [h₁ _ x.property,hf' x] at h'
  exact hy h'

theorem related_of_ann (hr : ResiduallyP G 2) (h : Generates U V S) (he : Extends U V S)
    {δ ε : G ≃* G} (hδ : U.map δ.toMonoidHom ≤ V)
    (hg : g ∈ V) (hε : ∀ x, ε x = g⁻¹ * δ x * g)
    (hn : core U δ ≠ ⊥) (ha : ann U (core U ε) ⊆ ann U (core U δ)) :
    ∃ y ∈ U, ∀ x ∈ core U δ, y*x*y⁻¹ ∈ core U ε := by
  obtain ⟨u,hu,hu'⟩ := marked_of_ann hr h he hδ hg hε hn ha
  change _ = QuotientGroup.mk (g⁻¹*1) at hu'
  rw [mul_one] at hu'
  obtain ⟨a,ha',heq⟩ := Subgroup.mem_map.mp (QuotientGroup.eq.mp hu')
  change δ a = u⁻¹ * g⁻¹ at heq
  refine ⟨a⁻¹,U.inv_mem ha',?_⟩
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_core.mp hx
  rw [mem_core,inv_inv,hε,map_mul,map_mul,map_inv,heq]
  refine ⟨U.mul_mem (U.mul_mem (U.inv_mem ha') hx) ha',?_⟩
  simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using
    U.mul_mem (U.mul_mem hu hx') (U.inv_mem hu)

end Parafree.Coherence.Factor
