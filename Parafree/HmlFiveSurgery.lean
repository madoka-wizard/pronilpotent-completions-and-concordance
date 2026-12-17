module

public import Parafree.HmlHandleBasing

/-!
# The two topological surgeries in dimension five
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

namespace Handle

open Pieces

abbrev Three := EuclideanSpace ℝ (Fin 3)
abbrev Four := EuclideanSpace ℝ (Fin 4)
abbrev LoopSphere := Skin ℂ

def unitCircle : LoopSphere ≃ₜ MeridianCircle :=
  (AddCircle.homeomorphCircle one_ne_zero).symm

theorem loop_connected : PathConnectedSpace LoopSphere := by
  have := path_circle
  exact unitCircle.symm.surjective.pathConnectedSpace unitCircle.symm.continuous

theorem loop_basis : LocalBasis LoopSphere := circle_basis.homeo unitCircle

def turns (x : LoopSphere) : FundamentalGroup LoopSphere x ≃* Turns :=
  (MulEquiv.ofBijective _ (homeo_pi unitCircle x)).trans (windingNumber _)

def once (x : LoopSphere) : FundamentalGroup LoopSphere x := generator (turns x)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
    (hx : LocalBasis X)

section

local instance : SimplyConnectedSpace (Skin Three) := round_simple 0

variable (f : Chart Three Three X) (o : ↥(U f ∩ V f))

include hx in
theorem sphere_operation :
    ∃ t : FundamentalGroup X o.val ≃* FundamentalGroup (Result f) ((seam f).left (u o)),
      t.toMonoidHom.comp (j o) = FundamentalGroup.map (seam f).enter (u o) := by
  have ht := simply_connected_core f (outer f o).2 hx (round_basis 1) (round_basis 1)
    (simple_pi _) (outer f o).1
  have he : slice f (outer f o).2 (outer f o).1 = o := (outer f).symm_apply_apply o
  rw [he] at ht
  exact ⟨MulEquiv.ofBijective _ ht,MonoidHom.ext fun g => common _ _ _ _ _ g⟩

end

section

local instance : PathConnectedSpace LoopSphere := loop_connected
local instance : SimplyConnectedSpace (Skin Four) := round_simple 1

variable (f : Chart ℂ Four X) (w : Width × Round 3) (x : LoopSphere)

include hx in
theorem circle_operation :
    ∃ t : FundamentalGroup X ((axis f) x) →*
        FundamentalGroup (Result f) ((seam f).left (u (slice f w x))),
      KillsExactly t {FundamentalGroup.map (axis f) x (once x)} := by
  obtain ⟨e,_,h⟩ := killing_axis f w hx loop_basis (round_basis 2) x (turns x)
  exact ⟨_,h⟩

def sectionCore : C(LoopSphere,↥(U f)) :=
  (incl inter_subset_left).comp (slice f w)

include hx in
theorem circle_relative :
    ∃ t : FundamentalGroup X (parallel f w x) →*
        FundamentalGroup (Result f) ((seam f).left (sectionCore f w x)),
      KillsExactly t {FundamentalGroup.map (parallel f w) x (once x)} ∧
      t.comp (FundamentalGroup.map (valMap (U f)) (sectionCore f w x)) =
        FundamentalGroup.map (seam f).enter (sectionCore f w x) := by
  exact ⟨mapOnGroup f hx loop_basis (round_basis 2) (slice f w x),
    cyclic_core _ _ _ _ _ _ (turns x),MonoidHom.ext fun g => common _ _ _ _ _ g⟩

include hx in
theorem circle_connected : PathConnectedSpace (Result f) :=
  result_path f hx loop_basis (round_basis 2)

omit [ConnectedSpace X] in
include hx in
theorem circle_basis_after : LocalBasis (Result f) :=
  result_basis f hx loop_basis (round_basis 2)

end

end Handle

end Parafree.Pro.Homology.Transport

end

