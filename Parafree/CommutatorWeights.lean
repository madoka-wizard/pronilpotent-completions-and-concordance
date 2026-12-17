module

public import Parafree.Basic
import Lean.Elab.Tactic.Omega

/-!
# Weights and maps of the lower central series
-/

@[expose] public section

namespace Parafree.Magnus

universe u v

open scoped commutatorElement

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {i j : ℕ}

theorem three_subgroups {A B C N : Subgroup G} [N.Normal]
    (h₁ : ⁅⁅B,C⁆,A⁆ ≤ N) (h₂ : ⁅⁅C,A⁆,B⁆ ≤ N) : ⁅⁅A,B⁆,C⁆ ≤ N := by
  let f := QuotientGroup.mk' N
  have E (U : Subgroup G) : U.map f = ⊥ ↔ U ≤ N := by
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [← E, Subgroup.map_commutator, Subgroup.map_commutator] at h₁ h₂ ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h₁ h₂

theorem lowerCentral_comm (G : Type u) [Group G] (i j : ℕ) :
    ⁅lowerCentral G i, lowerCentral G j⁆ ≤ lowerCentral G (i+j+1) := by
  induction i generalizing j with
  | zero =>
    rw [zero_add,Subgroup.commutator_comm]
    exact le_rfl
  | succ i ih =>
    change ⁅⁅lowerCentral G i, ⊤⁆, lowerCentral G j⁆ ≤ lowerCentral G (i+1+j+1)
    apply three_subgroups
    · rw [Subgroup.commutator_comm (⊤ : Subgroup G), Subgroup.commutator_comm,
        show i+1+j+1 = i+(j+1)+1 by omega]
      exact ih (j+1)
    · rw [Subgroup.commutator_comm (lowerCentral G j), show i+1+j+1 = i+j+1+1 by omega]
      exact Subgroup.commutator_mono (ih j) le_rfl

/-- Weight at least i, in the convention γ₁ = G. -/
abbrev weight (G : Type u) [Group G] (i : ℕ) := lowerCentral G (i-1)

theorem weight_mono (G : Type u) [Group G] (h : i ≤ j) :
    weight G j ≤ weight G i :=
  Subgroup.lowerCentralSeries_antitone ⊤ (Nat.sub_le_sub_right h _)

theorem weight_commutator {x y : G} (hx : x ∈ weight G i) (hy : y ∈ weight G j) :
    ⁅x,y⁆ ∈ weight G (i+j) := by
  have h := lowerCentral_comm G (i-1) (j-1) (Subgroup.commutator_mem_commutator hx hy)
  exact Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G)
    (show i+j-1 ≤ i-1+(j-1)+1 by omega) h

theorem map_lower (f : G →* Q) (hf : Function.Surjective f) (n : ℕ) :
    (lowerCentral G n).map f = lowerCentral Q n := by
  rw [lowerCentral, Subgroup.map_lowerCentralSeries,
    ← MonoidHom.range_eq_map, MonoidHom.range_eq_top_of_surjective _ hf]

theorem map_quotient_mem (f : G →* Q) (hf : Function.Surjective f)
    (h : f.ker ≤ lowerCentral G i) (x : G) :
    f x ∈ lowerCentral Q i ↔ x ∈ lowerCentral G i := by
  rw [← map_lower f hf]
  refine ⟨?_, fun hx => Subgroup.mem_map.mpr ⟨x,hx,rfl⟩⟩
  rintro ⟨y,hy,he⟩
  have hk : y⁻¹*x ∈ f.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  simpa using (lowerCentral G i).mul_mem hy (h hk)

end Parafree.Magnus
