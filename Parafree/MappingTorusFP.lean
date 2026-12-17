module

public import Parafree.MappingRules
import Lean.Elab.Tactic.Omega

/-!
# Finite presentability of a finitely generated free-by-cyclic group
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {S : Type u} {D : Type v} [Group D] {χ : G →* Multiplicative ℤ}
  {s : Splitting χ} {π : FreeGroup S →* G} {r : FreeGroup S}
  {U V : Subgroup χ.ker} {α : χ.ker ≃* χ.ker} {F : χ.ker → FreeGroup S}

theorem rules_generate {A : Set χ.ker} {D₀ : Subgroup χ.ker} {Y : Finset χ.ker}
    [IsFreeGroup χ.ker] (hr : ResiduallyP χ.ker 2)
    (ht : ∀ x, (α x).val = s.t * x.val * s.t⁻¹)
    (hu : U.FG) (hd : D₀ ≤ U) (hy : Generates U (step α U) Y)
    (hm : Optimum α D₀ Y.card)
    (hA : Subgroup.closure A = U)
    (hgen : ∀ i, s.part (π (FreeGroup.of i)) ∈ U) (hF : Law (step α U) F) :
    π.ker ≤ Subgroup.normalClosure (rules s π r α F A) := by
  let N := Subgroup.normalClosure (rules s π r α F A)
  let φ := QuotientGroup.mk' N
  have hh : rules s π r α F A ⊆ φ.ker := fun _ h => MonoidHom.mem_ker.mpr
    ((QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure h))
  obtain ⟨hl,ha⟩ := rules_compatible hA hF φ hh
  have hn (n : ℕ) : ∃ g, Compatible α U (φ ∘ F) (φ r) n g := by
    obtain ⟨B,g,_,_,h⟩ := compatible_all hr hu hd hy hm hl ha n
    exact ⟨g,h⟩
  have hi : π.ker ≤ φ.ker := by
    apply Balanced.kernel_inclusion (s := s) π φ ht hn
    intro i
    have he := MonoidHom.mem_ker.mp (hh (Or.inr ⟨i,rfl⟩))
    simp only [generator,map_mul,map_inv,mul_inv_eq_one,map_zpow] at he
    rw [he]
    have h := Balanced.mul (q := χ.ker.subtype) (t := s.t) (a := φ r)
      (f := φ ∘ F) (α := α) ht (.base (hgen i)) (.power ht (χ (π (FreeGroup.of i))).toAdd)
    rw [Subgroup.subtype_apply,s.reconstruct] at h
    exact h
  exact fun _ h => (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp (hi h))

theorem mapping_fp [Group.FG G] [IsFreeGroup χ.ker] (s : Splitting χ)
    (hr : ResiduallyP χ.ker 2) : Group.IsFinitelyPresented G := by
  classical
  obtain ⟨S,hS,π,hπ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp
    (inferInstance : Group.FG G)
  let _ := hS.fintype
  let k (i : S) := s.part (π (FreeGroup.of i))
  let D₀ := Subgroup.closure (Set.range k)
  have hD : D₀.FG := (Subgroup.fg_iff _).mpr ⟨_,rfl,Set.finite_range k⟩
  let α : χ.ker ≃* χ.ker := MulAut.conjNormal s.t
  have ht (x : χ.ker) : (α x).val = s.t * x.val * s.t⁻¹ := rfl
  obtain ⟨U,Y,hu,hd,hy,hm⟩ := optimum α hD
  have hgen : ∀ i, s.part (π (FreeGroup.of i)) ∈ U :=
    fun i => hd (Subgroup.subset_closure (Set.mem_range_self i))
  obtain ⟨A,hA,hfin⟩ := (Subgroup.fg_iff _).mp hu
  obtain ⟨F,hF,hsec⟩ := lift_free_law (step α U) hπ
  obtain ⟨r,htr⟩ := hπ s.t
  apply Group.IsFinitelyPresented.of_surjective π hπ
  refine ⟨rules s π r α F A,(hfin.image _).union (Set.finite_range _),le_antisymm ?_
    (rules_generate hr ht hu hd hy hm hA hgen hF)⟩
  exact Subgroup.normalClosure_le_normal (rules_valid htr ht hsec
    (by rw [← hA];exact Subgroup.subset_closure) hgen)

end Parafree.Coherence
