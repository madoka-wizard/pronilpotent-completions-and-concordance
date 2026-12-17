module

public import Parafree.AffineFreeness
public import Parafree.MagnusSummary
import Lean.Elab.Tactic.Omega

/-!
# The free kernel and the lower bound for integral cohomological dimension
-/

@[expose] public section

namespace Parafree

universe u

open CategoryTheory MulAction

variable {G : Type u} [Group G] [Group.FG G] {r p : ℕ}


theorem countable_fg (G : Type u) [Group G] [Group.FG G] : Countable G := by
  obtain ⟨S,hs,hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  have hc : Countable S := Set.countable_coe_iff.mpr hf.countable
  have hc' : Countable (FreeGroup S) := Quot.mk_surjective.countable
  let f : FreeGroup S →* G := FreeGroup.lift (fun x : S => x.val)
  have he : f.range = ⊤ := by
    apply top_unique
    rw [← hs]
    refine (Subgroup.closure_le _).mpr ?_
    intro x hx
    exact ⟨FreeGroup.of ⟨x,hx⟩,FreeGroup.lift_apply_of⟩
  exact (MonoidHom.range_eq_top.mp he).countable

theorem IsParafree.free_kernel_of_level (h : IsParafree G r) (hp : p.Prime)
    {A Y : Type u} [DivisionRing A] [AddCommGroup Y] [Module A Y]
    {δ : SeparatingDerivation G A Y} (L : LevelExpansion.{u,u,u,u,u,u} δ p) :
    IsFreeGroup L.χ.ker := by
  have : Countable G := countable_fg G
  have : NeZero p := ⟨hp.ne_zero⟩
  have hi := kernelInclusion_injective L.χ
  exact L.data.cocycle.isFreeGroup (h.noFiniteSubgroups.of_injective _ hi)
    (Almost.on_subgroup (h.residuallyP 2 Nat.prime_two) hi)
    (L.data.stabilizer_cyclic hp (CyclicCentralizers.of_injective h.cyclic_centralizers _ hi) hi L.compatible)

theorem IsParafree.cover_of_local_expansions [Nontrivial G] (h : IsParafree G r)
    (hl : HasLocalExpansions G) (p : ℕ) (hp : p.Prime) : HasFreeKernelCover G p := by
  obtain ⟨D,hD,ρ,hloc,hexp⟩ := hl p hp
  obtain ⟨Y,hY,hM,δ,hδ⟩ := separating_of_localization hp h.cyclic_centralizers hloc
  let _ := δ.finite_span
  obtain ⟨L⟩ := hexp (h.isRFRSChain hp) δ.span δ.restrictSpan hδ
  exact ⟨pSeries G p L.i,inferInstance,h.series_index hp L.i,L.χ,L.onto,
    h.free_kernel_of_level hp L⟩

theorem IsParafree.free_of_cd_le_one (h : IsParafree G r)
    (hd : HasProjectiveDimensionLT (Bounds.trivial G) 2) : IsFreeGroup G := by
  have : Countable G := countable_fg G
  let _ := (Bounds.dimension_one_iff G).mp hd
  obtain ⟨c,he⟩ := Relative.affine_of_projective (G := G)
  apply c.isFreeGroup h.noFiniteSubgroups (h.residuallyP 2 Nat.prime_two)
  intro v
  rw [h.noFiniteSubgroups (stabilizer G v) (Relative.finite_vertex he v)]
  infer_instance

theorem IsParafree.cd_of_covers [Nontrivial G] (h : IsParafree G r)
    (h₂ : HasFreeKernelCover G 2) (h₃ : HasFreeKernelCover G 3) :
    IntegralCohomologicalDimensionFormula G := by
  refine ⟨fun hs => @Bounds.dimension_zero G _ hs,fun _ _ => Bounds.dimension_one,?_⟩
  intro hn
  have hd := h.cd_le_two_of_covers h₂ h₃
  have hl : ¬ HasProjectiveDimensionLT (Bounds.trivial G) 2 :=
    fun hle => hn (h.free_of_cd_le_one hle)
  have he := le_antisymm hd ((projectiveDimension_ge_iff _ 2).mpr hl)
  simpa using he

end Parafree
