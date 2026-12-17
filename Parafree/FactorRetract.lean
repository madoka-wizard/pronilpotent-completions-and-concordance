module

public import Parafree.MarkedOrbit
import Lean.Elab.Tactic.Omega

/-!
# Homomorphisms from an intersection with a free factor
-/

@[expose] public section

namespace Parafree.Coherence.Factor

universe u v w

variable {G : Type u} [Group G]

open Dehn.Extension

variable {U V J : Subgroup G} {D : Type u} [Group D] {S : Set G}
    {x y g : G} {q : G ⧸ J}

theorem extend_intersection (h : Generates U V S) (he : Extends U V S)
    (hj : J ≤ V) {f : G → D} (hf : Law (U ⊓ J) f) :
    ∃ k : G → D, Law J k ∧ (∀ x ∈ U ⊓ J, k x = f x) ∧
      ∀ g ∈ V, ¬Mark (J := J) U (g⁻¹ • start J) →
        ∀ x ∈ U, g*x*g⁻¹ ∈ J → k (g*x*g⁻¹) = 1 := by
  obtain ⟨c,hc,h₁,h₂⟩ := marked_cocycle hf
  obtain ⟨d,hd,h₃,_⟩ := cocycle_extension h he hc
  refine ⟨fun x => d x (start J),hd.at_start hj,?_,?_⟩
  · intro x hx
    dsimp only
    rw [h₃ x hx.1,h₁ x hx]
  intro g hg hn x hx hx'
  exact hd.vanish hg (h.le hx) hx' (by rw [h₃ x hx];exact h₂ _ _ hn)

def core (U : Subgroup G) (δ : G ≃* G) := U ⊓ U.comap δ.toMonoidHom

theorem mem_core {δ : G ≃* G} : x ∈ core U δ ↔ x ∈ U ∧ δ x ∈ U := Iff.rfl

theorem core_le {δ : G ≃* G} : core U δ ≤ U := inf_le_left

theorem extend_core (h : Generates U V S) (he : Extends U V S)
    {δ : G ≃* G} (hδ : U.map δ.toMonoidHom ≤ V)
    {f : G → D} (hf : Law (core U δ) f) :
    ∃ k : G → D, Law U k ∧ (∀ x ∈ core U δ, k x = f x) ∧
      ∀ g ∈ V, ¬Mark (J := U.map δ.toMonoidHom) U (g⁻¹ • start (U.map δ.toMonoidHom)) →
        ∀ x ∈ U, g⁻¹ * δ x * g ∈ U → k x = 1 := by
  let J := U.map δ.toMonoidHom
  have inv {x : G} (hx : x ∈ U ⊓ J) : δ.symm x ∈ core U δ := by
    obtain ⟨y,hy,hy'⟩ := Subgroup.mem_map.mp hx.2
    change δ y = x at hy'
    rw [mem_core,δ.apply_symm_apply]
    exact ⟨by rw [← hy',δ.symm_apply_apply];exact hy,hx.1⟩
  have hL : Law (U ⊓ J) (fun x => f (δ.symm x)) := by
    intro x hx y hy
    dsimp only
    rw [map_mul,hf _ (inv hx) _ (inv hy)]
  obtain ⟨k,hl,hk,hz⟩ := extend_intersection h he hδ hL
  have hmem {x : G} (hx : x ∈ U) : δ x ∈ J := Subgroup.mem_map.mpr ⟨x,hx,rfl⟩
  refine ⟨fun x => k (δ x),?_,?_,?_⟩
  · intro x hx y hy
    dsimp only
    rw [map_mul,hl _ (hmem hx) _ (hmem hy)]
  · intro x hx
    dsimp only
    rw [hk (δ x) ⟨hx.2,hmem hx.1⟩,δ.symm_apply_apply]
  intro g hg hn x hx hh
  have heq : g * (g⁻¹ * δ x * g) * g⁻¹ = δ x := by rw [← mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right]
  have hv := hz _ hg hn _ hh (heq.symm ▸ hmem hx)
  rwa [heq] at hv

theorem retract_core (h : Generates U V S) (he : Extends U V S)
    {δ : G ≃* G} (hδ : U.map δ.toMonoidHom ≤ V) :
    ∃ r : U →* (core U δ), ∀ b : core U δ, r (Subgroup.inclusion core_le b) = b := by
  obtain ⟨f,hf,hf'⟩ := Law.extend (MonoidHom.id (core U δ))
  obtain ⟨k,hk,h₁,_⟩ := extend_core h he hδ hf
  exact ⟨hk.hom,fun b => (h₁ _ b.property).trans (hf' b)⟩

end Parafree.Coherence.Factor
