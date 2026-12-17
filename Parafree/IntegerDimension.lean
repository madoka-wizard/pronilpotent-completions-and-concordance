module

public import Parafree.GeneralABCD
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Lean.Elab.Tactic.Omega

/-!
# Projective dimension in modules over a group ring
-/

@[expose] public section

noncomputable section

namespace Parafree.Bounds

open CategoryTheory CategoryTheory.Limits Relative
open scoped MonoidAlgebra

universe u

variable {k G : Type u} [CommRing k] [Group G]

set_option backward.isDefEq.respectTransparency.types false in
theorem module_pd_iff (M : ModuleCat.{u} k[G]) (n : ℕ) :
    HasProjectiveDimensionLE M n ↔
      HasProjectiveDimensionLE (Rep.ofModuleMonoidAlgebra.obj M) n := by
  induction n generalizing M with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLE_zero,
      ← projective_iff_hasProjectiveDimensionLE_zero,← IsProjective.iff_projective]
    exact module_projective_iff_rep k G M
  | succ n ih =>
    let S := M.projectiveShortComplex
    have hs := M.shortExact_projectiveShortComplex
    have ht := hs.map_of_exact Rep.ofModuleMonoidAlgebra
    have hp : Projective S.X₂ := inferInstance
    have hq := Functor.projective_obj Rep.ofModuleMonoidAlgebra S.X₂
    exact (hs.hasProjectiveDimensionLT_X₃_iff n hp).trans
      ((ih S.X₁).trans (ht.hasProjectiveDimensionLT_X₃_iff n hq).symm)

theorem module_pd (M : ModuleCat.{u} k[G]) :
    projectiveDimension M = projectiveDimension (Rep.ofModuleMonoidAlgebra.obj M) := by
  refine eq_of_forall_ge_iff (fun N => ?_)
  induction N with
  | bot =>
    simp only [le_bot_iff,projectiveDimension_eq_bot_iff,
      ModuleCat.isZero_iff_subsingleton,Rep.isZero_iff]
    exact Iff.rfl
  | coe n =>
    induction n with
    | top => simp
    | coe n =>
      norm_cast
      simp only [projectiveDimension_le_iff]
      exact module_pd_iff M n

theorem dimension_base (k G : Type u) [CommRing k] [Group G] :
    projectiveDimension (ModuleCat.of k[G] (Base k G)) =
      projectiveDimension (Rep.trivial k G k) :=
  (module_pd _).trans (projectiveDimension_eq_of_iso (baseIso k G))

end Parafree.Bounds

end

/-!
## Removing the lift from the coefficient ring
-/

noncomputable section

namespace Parafree.Bounds

open CategoryTheory CategoryTheory.Limits Relative
open scoped MonoidAlgebra

universe u v

variable {k G : Type u} [CommRing k] [Group G]

theorem aug_single {k : Type v} [CommRing k] (g : G) (a : k) :
    Relative.augmentation k G (MonoidAlgebra.single g a) = a := by
  change MonoidAlgebra.lift k k G (1 : G →* k) (MonoidAlgebra.single g a) = a
  rw [MonoidAlgebra.lift_single]
  exact mul_one _

def ringDown (G : Type u) [Group G] : (ZCoeff.{u})[G] ≃+* ℤ[G] :=
  MonoidAlgebra.mapRingEquiv G ULift.ringEquiv

theorem aug_down (x : (ZCoeff.{u})[G]) :
    Relative.augmentation ℤ G (ringDown G x) = ULift.ringEquiv (Relative.augmentation ZCoeff G x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | single g a =>
    rw [ringDown,MonoidAlgebra.mapRingEquiv_single,aug_single,aug_single]

attribute [local instance] RingHomInvPair.of_ringEquiv

def baseDown (G : Type u) [Group G] :
    Base ZCoeff.{u} G ≃ₛₗ[RingHomClass.toRingHom (ringDown G)] ULift.{u} (Base ℤ G) where
  toFun x := ⟨(show ZCoeff.{u} from x).down⟩
  invFun x := (⟨x.down⟩ : ZCoeff.{u})
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' := by
    intro a x
    apply ULift.ext
    change (Relative.augmentation ZCoeff G a).down * (show ZCoeff.{u} from x).down =
      Relative.augmentation ℤ G (ringDown G a) * (show ZCoeff.{u} from x).down
    rw [aug_down]
    rfl

end Parafree.Bounds

end

/-!
## The integral dimension as a dimension over the integral group ring
-/

noncomputable section

namespace Parafree.Bounds

open CategoryTheory CategoryTheory.Limits Relative
open scoped MonoidAlgebra

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- Only the carrier of the rank-one module is lifted to the universe of G. -/
abbrev constantIntegers (G : Type u) [Group G] : ModuleCat.{u} ℤ[G] :=
  ModuleCat.of ℤ[G] (ULift.{u} (Base ℤ G))

theorem integer_pd (G : Type u) [Group G] :
    projectiveDimension (constantIntegers G) = projectiveDimension (trivial G) := by
  have he : projectiveDimension (ModuleCat.of (ZCoeff.{u})[G] (Base ZCoeff G)) =
      projectiveDimension (constantIntegers G) :=
    ModuleCat.projectiveDimension_eq_of_semiLinearEquiv (ringDown G) (baseDown G)
  exact he.symm.trans (dimension_base ZCoeff G)

theorem integer_action (g : G) (x : constantIntegers G) :
    MonoidAlgebra.of ℤ G g • x = x := by
  apply ULift.ext
  change Relative.augmentation ℤ G (unitVec ℤ g) * (show ℤ from x.down) = (show ℤ from x.down)
  rw [augmentation_unitVec,one_mul]

theorem integer_dimension {r : ℕ} [Group.FG G] (h : IsParafree G r) :
    let d := projectiveDimension (constantIntegers G)
    (Subsingleton G → d = 0) ∧ (Nontrivial G → IsFreeGroup G → d = 1) ∧
    (¬ IsFreeGroup G → d = 2) := by
  rw [integer_pd]
  exact h.cohomological_dimension

end Parafree.Bounds

end
