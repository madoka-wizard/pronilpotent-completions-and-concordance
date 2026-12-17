module

public import Parafree.HmlHandleEffect

/-!
# Parallel copies of the attaching core and their normal closures
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

namespace Handle

open Pieces

variable {E N X : Type} [NormedAddCommGroup E] [NormedAddCommGroup N] [TopologicalSpace X]
    (f : Chart E N X)

def axis : C(Skin E,X) := ⟨fun x => f.e () (0,x),
  (f.chart ()).continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem axis_embedding [ProperSpace E] [T2Space X] : IsEmbedding (axis f) :=
  ((axis f).continuous.isClosedEmbedding
    fun _ _ h => congrArg Prod.snd ((f.chart ()).injective h)).isEmbedding

variable [NormedSpace ℝ N] (w : Width × Skin N)

def parallel : C(Skin E,X) := ⟨fun x => f.e () ((inward w).val,x),
  (f.chart ()).continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem parallel_annulus {x : Skin E} (p : Path x x) :
    Annulus (p.map (axis f).continuous) (p.map (parallel f w).continuous) := by
  let H : C(I × I,X) := ⟨fun z => f.e () (z.1.val • (inward w).val,p z.2),
    (f.chart ()).continuous.comp
      (((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk
        (p.continuous.comp continuous_snd))⟩
  refine ⟨⟨H,?_,?_⟩,?_⟩
  · intro t
    change f.e () ((0:ℝ) • (inward w).val,p t) = f.e () (0,p t)
    rw [zero_smul]
  · intro t
    change f.e () ((1:ℝ) • (inward w).val,p t) = f.e () ((inward w).val,p t)
    rw [one_smul]
  intro s
  change f.e () (s.val • (inward w).val,p 0) = f.e () (s.val • (inward w).val,p 1)
  rw [p.source,p.target]

variable [ProperSpace N]

def slice : C(Skin E,↥(U f ∩ V f)) := ⟨fun x => (outer f).symm (x,w),
  (outer f).symm.continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem slice_bijective [SimplyConnectedSpace (Skin N)] (x : Skin E) :
    Function.Bijective (FundamentalGroup.map (slice f w) x) := by
  have := width_contractible
  have ht : TrivialPi (Width × Skin N) :=
    trivial_product (Homeomorph.refl _) (contractible_pi _) (simple_pi _)
  have he (y : Skin E) : firstCoord (outer f) (slice f w y) = y :=
    congrArg Prod.fst ((outer f).apply_symm_apply (y,w))
  exact (pi_left _ _ he x).of_comp_left (first_bij (outer f) ht _).1

theorem parallel_range [SimplyConnectedSpace (Skin N)] (x : Skin E) :
    range ((j (slice f w x)).comp (i (slice f w x))) =
      range (FundamentalGroup.map (parallel f w) x) := by
  let o := slice f w x
  have he (g : FundamentalGroup (Skin E) x) :
      j o (i o (FundamentalGroup.map (slice f w) x g)) =
        FundamentalGroup.map (parallel f w) x g := by
    obtain ⟨p,rfl⟩ := cls_surj g
    rfl
  ext a
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨v,rfl⟩ := (slice_bijective f w x).2 g
    exact ⟨v,(he v).symm⟩
  rintro ⟨v,rfl⟩
  exact ⟨_,he v⟩

variable [NormedSpace ℝ E] [ProperSpace E] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] [PathConnectedSpace (Skin E)] [SimplyConnectedSpace (Skin N)]
    (hx : LocalBasis X) (he : LocalBasis (Skin E)) (hn : LocalBasis (Skin N))

theorem kills_parallel (x : Skin E) :
    KillsExactly (mapOnGroup f hx he hn (slice f w x))
      (range (FundamentalGroup.map (parallel f w) x)) := by
  have h := kills_overlap f hx he hn (slice f w x)
  erw [parallel_range f w x] at h
  exact h

end Handle

end Parafree.Pro.Homology.Transport

end

