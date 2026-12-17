module

public import Parafree.HmlHandleCore

/-!
# Circle and simply connected core surgeries with explicit boundary compatibility
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {A B G : Type} [Group A] [Group B] [Group G] {f : A →* B} {g : G →* A}

theorem KillsExactly.generator (h : KillsExactly f (range g))
    (c : G) (hc : ∀ y, ∃ n : ℤ, c ^ n = y) : KillsExactly f {g c} := by
  refine ⟨h.onto,h.ker.trans (le_antisymm ?_ ?_)⟩
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨a,rfl⟩
    obtain ⟨n,rfl⟩ := hc a
    rw [map_zpow]
    exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (mem_singleton _)) _
  exact Subgroup.normalClosure_mono (singleton_subset_iff.mpr (mem_range_self _))

theorem KillsExactly.trivial [Subsingleton G] (h : KillsExactly f (range g)) :
    Function.Bijective f := by
  refine ⟨(MonoidHom.ker_eq_bot_iff _).mp (le_bot_iff.mp ?_),h.onto⟩
  rw [h.ker]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨y,rfl⟩
  rw [Subsingleton.elim y 1,map_one]
  exact Subgroup.one_mem _

namespace Handle

open Pieces

variable {E N X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [ProperSpace N] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X]
    [PathConnectedSpace (Skin E)] [SimplyConnectedSpace (Skin N)]
    (f : Chart E N X) (w : Width × Skin N)
    (hx : LocalBasis X) (he : LocalBasis (Skin E)) (hn : LocalBasis (Skin N))

theorem simply_connected_core (hs : TrivialPi (Skin E)) (x : Skin E) :
    Function.Bijective (mapOnGroup f hx he hn (slice f w x)) := by
  have := hs x
  exact (kills_parallel f w hx he hn x).trivial

theorem cyclic_core (x : Skin E) (e : FundamentalGroup (Skin E) x ≃* Turns) :
    KillsExactly (mapOnGroup f hx he hn (slice f w x))
      {FundamentalGroup.map (parallel f w) x (generator e)} :=
  (kills_parallel f w hx he hn x).generator _ (generator_powers e)

theorem relative_to_boundary (o : ↥(U f ∩ V f)) {D : Type} [TopologicalSpace D]
    (b : C(D,↥(U f))) (z : D) (r : Path (b z) (u o)) :
    let q := (FundamentalGroup.fundamentalGroupMulEquivOfPath r).toMonoidHom.comp
      (FundamentalGroup.map b z)
    (mapOnGroup f hx he hn o).comp ((j o).comp q) =
      (FundamentalGroup.map (seam f).enter (u o)).comp q :=
  MonoidHom.ext fun _ => common _ _ _ _ _ _

theorem killing_axis (x : Skin E) (e : FundamentalGroup (Skin E) x ≃* Turns) :
    ∃ t : FundamentalGroup X (axis f x) ≃* FundamentalGroup X (parallel f w x),
      t (FundamentalGroup.map (axis f) x (generator e)) =
        FundamentalGroup.map (parallel f w) x (generator e) ∧
      KillsExactly ((mapOnGroup f hx he hn (slice f w x)).comp t.toMonoidHom)
        {FundamentalGroup.map (axis f) x (generator e)} := by
  obtain ⟨p,hp⟩ := cls_surj (generator e)
  obtain ⟨t,ht⟩ := (parallel_annulus f w p).base_change
  have hy : t (FundamentalGroup.map (axis f) x (generator e)) =
        FundamentalGroup.map (parallel f w) x (generator e) := by
    rw [← hp]
    exact ht
  have hk := (cyclic_core f w hx he hn x e).precompose t
  erw [image_singleton,← hy,MulEquiv.symm_apply_apply] at hk
  exact ⟨t,hy,hk⟩

end Handle

end Parafree.Pro.Homology.Transport

end

