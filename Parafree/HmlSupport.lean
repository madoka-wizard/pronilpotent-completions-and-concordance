module

public import Parafree.HomologicalBounds
import Lean.Elab.Tactic.Omega

/-!
# Finite support and passage to arbitrary subgroups
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology

open CategoryTheory CategoryTheory.Limits groupHomology

universe u

variable {k G : Type u} [CommRing k] [Group G] (M : Rep.{u} k G)

theorem vanishing_iff (n : ℕ) :
    IsZero (groupHomology M (n+1)) ↔
      ∀ x : (inhomogeneousChains M).X (n+1),
        (inhomogeneousChains M).d (n+1) n x = 0 →
          ∃ y, (inhomogeneousChains M).d (n+2) (n+1) y = x := by
  rw [groupHomology, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  rfl

abbrev includeChains (H : Subgroup G) :=
  chainsMap (B := M) H.subtype (𝟙 (Rep.res H.subtype M))

theorem supported (n : ℕ) (x : (inhomogeneousChains M).X n) :
    ∃ S : Finset G, ∀ H : Subgroup G, (∀ a ∈ S, a ∈ H) →
      ∃ y, (includeChains M H).f n y = x := by
  classical
  change (Fin n → G) →₀ M at x
  induction x using Finsupp.induction with
  | zero => exact ⟨∅,fun _ _ => ⟨0,map_zero _⟩⟩
  | single_add a b x _ _ ih =>
    obtain ⟨S,hS⟩ := ih
    refine ⟨S ∪ Finset.univ.image a,fun H hH => ?_⟩
    obtain ⟨y,hy⟩ := hS H fun g hg => hH g (Finset.mem_union_left _ hg)
    let w : Fin n → H := fun i =>
      ⟨a i,hH _ (Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ _)))⟩
    have h : (includeChains M H).f n (Finsupp.single w b) = Finsupp.single a b :=
      chainsMap_f_single (B := M) H.subtype (𝟙 (Rep.res H.subtype M)) n w b
    exact ⟨Finsupp.single w b + y,by rw [map_add,h,hy]⟩

/-- Only the map on chains must be injective. The induced map on homology
may have a nontrivial kernel. -/
theorem vanishing_of_local (n : ℕ)
    (h : ∀ S : Finset G, ∃ H : Subgroup G, (∀ a ∈ S, a ∈ H) ∧
      IsZero (groupHomology (Rep.res H.subtype M) (n+1))) :
    IsZero (groupHomology M (n+1)) := by
  apply (vanishing_iff M n).mpr
  intro x hx
  obtain ⟨S,hS⟩ := supported M (n+1) x
  obtain ⟨H,hH,hh⟩ := h S
  obtain ⟨y,hy⟩ := hS H hH
  let c := includeChains M H
  have hc : Function.Injective ((c.f n) : _ → _) :=
    (ModuleCat.mono_iff_injective _).mp
      (chainsMap_f_map_mono (B := M) H.subtype (𝟙 _) H.subtype_injective n)
  have hz : (inhomogeneousChains (Rep.res H.subtype M)).d (n+1) n y = 0 := by
    apply hc
    rw [map_zero,← ModuleCat.comp_apply,← c.comm,ModuleCat.comp_apply,hy,hx]
  obtain ⟨z,hz'⟩ := (vanishing_iff _ _).mp hh y hz
  refine ⟨c.f _ z,?_⟩
  rw [← ModuleCat.comp_apply,c.comm,ModuleCat.comp_apply,hz',hy]

theorem vanishing_of_fg (n : ℕ) (h : ∀ H : Subgroup G, H.FG →
    IsZero (groupHomology (Rep.res H.subtype M) (n+1))) :
    IsZero (groupHomology M (n+1)) := by
  apply vanishing_of_local M n
  intro S
  exact ⟨Subgroup.closure (S : Set G),fun _ ha => Subgroup.subset_closure ha,
    h _ ⟨S,rfl⟩⟩

end Parafree.Pro.Homology
