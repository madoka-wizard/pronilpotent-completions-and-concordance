module

public import Parafree.HmlLinkImage
import Lean.Elab.Tactic.Omega

/-!
# Normal generation, vanishing longitudes and the smaller bar cone
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Orr

open CategoryTheory CategoryTheory.Limits

variable {F L : Type} [Group F] [Group L] {j : F →* L} (h : Stages j)

theorem normally (hn : Subgroup.normalClosure (Set.range j) = ⊤) :
    Subgroup.normalClosure (Set.range (meridians h)) = ⊤ := by
  let N := Subgroup.normalClosure (Set.range (meridians h))
  have hk : Subgroup.normalClosure (Set.range j) ≤ N.comap (onto h) := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨a,rfl⟩
    exact Subgroup.subset_normalClosure ⟨a,rfl⟩
  rw [hn] at hk
  apply top_unique
  intro b _
  obtain ⟨x,rfl⟩ := (linkMap h).rangeRestrict_surjective b
  exact hk (Subgroup.mem_top x)

/-- A peripheral map kills the longitude and hence factors through
the first projection, with its prescribed meridian. -/
theorem peripheral {a : F} {l : L} (hl : ∀ i, l ∈ lowerCentral L i)
    (u : L) (m n : ℤ) (hu : u = j a ^ m * l ^ n) :
    onto h u = meridians h a ^ m := by
  rw [hu,map_mul,map_zpow,map_zpow,longitude h hl,one_zpow,mul_one]
  rfl

variable {α : Type} [Finite α] [Group.FG L] {m : FreeGroup α →* L}

/-- Algebraic portion of the link argument. The hypotheses here are on
the group, the meridians and the longitudes. -/
theorem link_group (h : Stages m) (hn : Subgroup.normalClosure (Set.range m) = ⊤)
    (l : α → L) (hl : ∀ i n, l i ∈ lowerCentral L n) :
    (linkMap h).ker = ⨅ n, lowerCentral L n ∧
    IsParafree (image h) (Nat.card α) ∧
    Subgroup.normalClosure (Set.range (meridians h)) = ⊤ ∧
    (∀ i, onto h (l i) = 1) ∧
    (∀ a, (image h).subtype (meridians h a) = unit (FreeGroup α) a) ∧
    ∀ n : ℕ, IsZero ((cone (barMap (meridians h))).homology n) := by
  have he (a) : (image h).subtype (meridians h a) = unit (FreeGroup α) a := link_meridian h a
  exact ⟨link_kernel h,(onto_full h).parafree (image h).subtype_injective he,
    normally h hn,fun i => longitude h (hl i),he,
    smaller_cone (onto_full h) (image h).subtype_injective he⟩

end Parafree.Pro.Homology.Orr
