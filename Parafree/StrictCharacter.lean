module

public import Parafree.FactorRetract
public import Parafree.PairCharacters
import Lean.Elab.Tactic.Omega

/-!
# Separating the image of a retraction by a character
-/

@[expose] public section

namespace Parafree.Coherence.Factor

universe u v w

variable {G : Type u} [Group G]

open Dehn.Extension

variable {U V J : Subgroup G} {D : Type u} [Group D] {S : Set G}
    {x y g : G} {q : G ⧸ J}

open Fractions

theorem finite_separate {p : ℕ} (hp : p.Prime) {Q : Type u} [Group Q] [Finite Q]
    (hq : IsPGroup p Q) (f : G →* Q) (B : Subgroup G)
    {x : G} (hx : ∀ b ∈ B, f b ≠ f x) :
    ∃ χ : G →* Cp p, B ≤ χ.ker ∧ Function.Surjective χ := by
  let C := B.map f.rangeRestrict
  have hc : C ≠ ⊤ := by
    intro he
    have hm : f.rangeRestrict x ∈ C := by rw [he];exact Subgroup.mem_top _
    obtain ⟨b,hb,hb'⟩ := Subgroup.mem_map.mp hm
    exact hx b hb (congrArg Subtype.val hb')
  have hf := hq.to_subgroup f.range
  obtain ⟨M,hm,hM,hne⟩ := maximal_normal hp hf hc
  let _ : Nontrivial (f.range ⧸ M) := QuotientGroup.nontrivial_iff.mpr hne
  obtain ⟨g,hg⟩ := finite_p_group_character hp (hf.to_quotient M)
  let χ := g.comp ((QuotientGroup.mk' M).comp f.rangeRestrict)
  refine ⟨χ,?_,hg.comp ((QuotientGroup.mk'_surjective M).comp f.rangeRestrict_surjective)⟩
  intro b hb
  have he : (f.rangeRestrict b : f.range ⧸ M) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (hm (Subgroup.mem_map.mpr ⟨_,hb,rfl⟩))
  change g (f.rangeRestrict b : f.range ⧸ M) = 1
  rw [he,map_one]

theorem strict_character (hr : ResiduallyP G 2) {B : Subgroup G}
    (r : G →* G) (hf : ∀ b ∈ B, r b = b) {x : G} (hx : r x ≠ x) :
    ∃ χ : G →* Cp 2, B ≤ χ.ker ∧ Function.Surjective χ := by
  obtain ⟨Q,hQ,hF,hq,π,hπ⟩ := hr _ (mt mul_inv_eq_one.mp hx)
  rw [map_mul,map_inv,ne_eq,mul_inv_eq_one] at hπ
  obtain ⟨n,hc⟩ := IsPGroup.iff_card.mp hq
  have hp : IsPGroup 2 (Q × Q) := IsPGroup.of_card (n := n+n)
    (by rw [Nat.card_prod,hc,pow_add])
  apply finite_separate Nat.prime_two hp (π.prod (π.comp r)) B (x := x)
  intro b hb he
  have h₁ : π b = π x := congrArg Prod.fst he
  have h₂ : π (r b) = π (r x) := congrArg Prod.snd he
  rw [hf _ hb,h₁] at h₂
  exact hπ h₂.symm

def Retracts (B U : Subgroup G) : Prop :=
  ∃ (hle : B ≤ U) (r : U →* B), ∀ b : B, r (Subgroup.inclusion hle b) = b

theorem Retracts.fg (h : Retracts J U) (hu : U.FG) : J.FG := by
  obtain ⟨h₁,r,hr⟩ := h
  have := (Group.fg_iff_subgroup_fg U).mpr hu
  exact (Group.fg_iff_subgroup_fg J).mp
    (Group.fg_of_surjective (f := r) (fun b => ⟨_,hr b⟩))

theorem Retracts.core_of (h : Generates U V S) (he : Extends U V S)
    {δ : G ≃* G} (hδ : U.map δ.toMonoidHom ≤ V) : Retracts (core U δ) U :=
  ⟨core_le,retract_core h he hδ⟩

end Parafree.Coherence.Factor
