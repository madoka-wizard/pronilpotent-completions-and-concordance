module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Tactic.Group
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The balanced binary icosahedral presentation in Remark 7.2
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Ico

/-- The determinant of the abelianized relations is a unit. We verify
perfection and the stronger central lifting property directly. -/
def rels : Set (FreeGroup Bool) :=
  {FreeGroup.of false ^ 3 * (FreeGroup.of true ^ 5)⁻¹,
    FreeGroup.of false ^ 3 * ((FreeGroup.of false * FreeGroup.of true)^2)⁻¹}

abbrev A := PresentedGroup rels

def x : A := PresentedGroup.of false
def y : A := PresentedGroup.of true

theorem cube : x^3 = y^5 := by
  have he := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of false ^ 3 * (FreeGroup.of true ^ 5)⁻¹) (Set.mem_insert _ _)
  rw [map_mul,map_pow,map_inv,map_pow] at he
  exact mul_inv_eq_one.mp he

theorem twist : x^3 = (x*y)^2 := by
  have he := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of false ^ 3 * ((FreeGroup.of false * FreeGroup.of true)^2)⁻¹)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [map_mul,map_pow,map_inv,map_pow,map_mul] at he
  exact mul_inv_eq_one.mp he

theorem generate (H : Subgroup A) (hx : x ∈ H) (hy : y ∈ H) : H = ⊤ := by
  apply top_unique
  rw [← PresentedGroup.closure_range_of rels]
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨b,rfl⟩
  cases b
  · exact hx
  · exact hy

variable {B : Type} [Group B]

def lift (a b : B) (h : a^3 = b^5) (k : a^3 = (a*b)^2) : A →* B :=
  PresentedGroup.toGroup (f := fun i : Bool => if i then b else a) (by
    intro w hw
    rcases (show w = _ ∨ w = _ from hw) with rfl|rfl
    · simp [h]
    · simp [k])

@[simp] theorem lift_x (a b : B) (h : a^3 = b^5) (k : a^3 = (a*b)^2) :
    lift a b h k x = a := PresentedGroup.toGroup.of _

@[simp] theorem lift_y (a b : B) (h : a^3 = b^5) (k : a^3 = (a*b)^2) :
    lift a b h k y = b := PresentedGroup.toGroup.of _

theorem hom_ext {f g : A →* B} (hx : f x = g x) (hy : f y = g y) : f = g := by
  let L : Subgroup A :=
    { carrier := {u | f u = g u}
      one_mem' := by simp
      mul_mem' := fun {u v} hu hv => by
        change f u = g u at hu
        change f v = g v at hv
        simp [hu,hv]
      inv_mem' := fun {u} hu => by
        change f u = g u at hu
        simp [hu] }
  have he := generate L hx hy
  exact MonoidHom.ext fun z => show z ∈ L from he.ge (Subgroup.mem_top _)

theorem perfect {V : Type} [CommGroup V] (f : A →* V) : f = 1 := by
  have h := congrArg f cube
  have k := congrArg f twist
  rw [map_pow,map_pow] at h
  rw [map_pow,map_pow,map_mul,mul_pow,pow_succ (f x) 2] at k
  have hx : f x = (f y)^2 := mul_left_cancel k
  have hy : (f y)^5 * f y = (f y)^5 * 1 := by
    rw [hx,← pow_mul] at h
    rw [← pow_succ,mul_one]
    exact h
  have hv : f y = 1 := mul_left_cancel hy
  exact hom_ext (by rw [hx,hv,one_pow];rfl) hv

theorem central (g : A) : Commute (y^5) g := by
  have H := generate (Subgroup.centralizer ({y^5} : Set A)) (by
    rw [← cube]
    exact Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl x).pow_right _).eq)
    (Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl y).pow_right _).eq)
  exact (Subgroup.mem_centralizer_singleton_iff.mp
    (H.ge (Subgroup.mem_top g))).symm

end Parafree.Pro.Homology.Revised.Ico

end
