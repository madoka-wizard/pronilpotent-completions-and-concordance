module

public import Parafree.MappingBalance
import Lean.Elab.Tactic.Omega

/-!
# Finite relators on a group mapping onto the integers
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {S : Type u} {D : Type v} [Group D] {χ : G →* Multiplicative ℤ}
  {s : Splitting χ} {π : FreeGroup S →* G} {r : FreeGroup S}
  {U V : Subgroup χ.ker} {α : χ.ker ≃* χ.ker} {F : χ.ker → FreeGroup S}

theorem lift_free_law (V : Subgroup χ.ker) [IsFreeGroup V] (hπ : Function.Surjective π) :
    ∃ F : χ.ker → FreeGroup S, Law V F ∧ ∀ x ∈ V, π (F x) = x.val := by
  choose v hv using hπ
  let f (i : IsFreeGroup.Generators V) := v (IsFreeGroup.of i).val.val
  let k : V →* FreeGroup S := IsFreeGroup.lift f
  have he : π.comp k = χ.ker.subtype.comp V.subtype := by
    apply IsFreeGroup.ext_hom
    intro i
    change π (IsFreeGroup.lift f (IsFreeGroup.of i)) = (IsFreeGroup.of i).val.val
    rw [IsFreeGroup.lift_of]
    exact hv _
  obtain ⟨F,hF,h⟩ := Law.extend k
  refine ⟨F,hF,?_⟩
  intro x hx
  rw [h ⟨x,hx⟩]
  exact DFunLike.congr_fun he ⟨x,hx⟩

theorem law_of_closure {U : Subgroup G} {A : Set G} {f k : G → D}
    (hA : Subgroup.closure A = U) (hf : Law U f) (hk : Law U k)
    (h : ∀ x ∈ A, f x = k x) : ∀ x ∈ U, f x = k x := by
  have hg : Generates ⊥ U A := by
    refine ⟨bot_le,?_,?_⟩
    · rw [← hA];exact Subgroup.subset_closure
    intro W _ ha
    rw [← hA];exact (Subgroup.closure_le _).mpr ha
  apply hg.eq_law hf hk _ h
  intro x hx
  rw [Subgroup.mem_bot.mp hx,hf.one,hk.one]

def relation (α : χ.ker ≃* χ.ker) (r : FreeGroup S) (F : χ.ker → FreeGroup S)
    (x : χ.ker) := F (α x) * (r * F x * r⁻¹)⁻¹

def generator (s : Splitting χ) (π : FreeGroup S →* G)
    (r : FreeGroup S) (F : χ.ker → FreeGroup S) (i : S) :=
  let v := π (FreeGroup.of i)
  FreeGroup.of i * (F (s.part v) * r^(χ v).toAdd)⁻¹

def rules (s : Splitting χ) (π : FreeGroup S →* G)
    (r : FreeGroup S) (α : χ.ker ≃* χ.ker) (F : χ.ker → FreeGroup S)
    (A : Set χ.ker) : Set (FreeGroup S) :=
  relation α r F '' A ∪ Set.range (generator s π r F)

variable {A : Set χ.ker}

theorem rules_valid (hr : π r = s.t)
    (ht : ∀ x, (α x).val = s.t * x.val * s.t⁻¹)
    (hF : ∀ x ∈ step α U, π (F x) = x.val)
    (ha : A ⊆ U) (hgen : ∀ i, s.part (π (FreeGroup.of i)) ∈ U) :
    rules s π r α F A ⊆ π.ker := by
  rintro _ (⟨x,hx,rfl⟩|⟨i,rfl⟩)
  · apply MonoidHom.mem_ker.mpr
    rw [relation,map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul,
      map_inv,hr,hF _ (step_in α (ha hx)),hF _ (le_step (ha hx)),ht]
  apply MonoidHom.mem_ker.mpr
  simp only [generator,map_mul,map_inv,mul_inv_eq_one,map_zpow,hr,
    hF _ (le_step (hgen i)),s.reconstruct]

theorem rules_compatible (hA : Subgroup.closure A = U)
    (hF : Law (step α U) F) (φ : FreeGroup S →* D) (hh : rules s π r α F A ⊆ φ.ker) :
    Law (step α U) (φ ∘ F) ∧
    ∀ x ∈ U, φ (F (α x)) = φ r * φ (F x) * (φ r)⁻¹ := by
  have hl : Law (step α U) (φ ∘ F) := by
    intro x hx y hy
    simp only [Function.comp_apply,hF _ hx _ hy,map_mul]
  refine ⟨hl,law_of_closure hA (shift_law hl) (conjugate_law (hl.restrict le_step) (φ r)) ?_⟩
  intro x hx
  have h := MonoidHom.mem_ker.mp (hh (Or.inl ⟨x,hx,rfl⟩))
  rw [relation,map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul,map_inv] at h
  exact h

end Parafree.Coherence
