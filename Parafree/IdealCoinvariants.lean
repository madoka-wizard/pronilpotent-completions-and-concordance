module

public import Parafree.Displacement
public import Parafree.RelativeStep
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Ring.ULift

/-!
# Integral coinvariants of a relative ideal

Any invariant additive map factors through the abelianization of the
subgroup. All scalar arguments here use the lifted integers of the same
universe as the group, as required by mathlib's group homology.
-/

@[expose] public section

noncomputable section

namespace Parafree.Relative

universe u v w

open scoped MonoidAlgebra

abbrev ZCoeff := ULift.{u} ℤ

def augmentation (k : Type v) [CommRing k] (G : Type u) [Group G] : k[G] →+* k :=
  (MonoidAlgebra.lift k k G (1 : G →* k)).toRingHom

@[simp] theorem augmentation_unitVec (k : Type v) [CommRing k] {G : Type u} [Group G] (g : G) :
    augmentation k G (unitVec k g) = 1 := by
  change MonoidAlgebra.lift k k G (1 : G →* k) (MonoidAlgebra.of k G g) = 1
  rw [MonoidAlgebra.lift_of]
  rfl

variable {G : Type u} [Group G] {K H : Subgroup G}

abbrev integral (K : Subgroup G) := ideal ZCoeff.{u} K

variable {M : Type w} [AddCommGroup M]

def Invariant (f : integral K →+ M) : Prop :=
  ∀ (g : G) (x : integral K), f (unitVec ZCoeff g • x) = f x

theorem Invariant.smul (f : integral K →+ M) (hf : Invariant f)
    (a : (ZCoeff.{u})[G]) (x : integral K) :
    f (a • x) = (augmentation ZCoeff G a).down • f x := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change f (unitVec ZCoeff g • x) = (augmentation ZCoeff G (unitVec ZCoeff g)).down • f x
    rw [hf g, augmentation_unitVec]
    exact (one_smul ℤ _).symm
  | add a b ha hb =>
    rw [add_smul, map_add, ha, hb, map_add]
    exact (add_smul (augmentation ZCoeff G a).down (augmentation ZCoeff G b).down _).symm
  | smul a b hb =>
    have he : a • b = a.down • b := by
      have hh : (a.down : ZCoeff.{u}) = a := by ext; simp
      rw [← Int.cast_smul_eq_zsmul ZCoeff.{u}, hh]
    rw [he, smul_assoc, map_zsmul, hb, map_zsmul]
    change a.down • ((augmentation ZCoeff G b).down • f x) =
      (a.down • (augmentation ZCoeff G b).down) • f x
    rw [smul_assoc]

theorem invariant_ext {f g : integral K →+ M} (hf : Invariant f) (hg : Invariant g)
    (h : ∀ l, f (delta ZCoeff K l) = g (delta ZCoeff K l)) : f = g := by
  apply AddMonoidHom.ext
  exact ideal_induction ZCoeff (fun x => f x = g x) h (by rw [map_zero, map_zero])
    (fun a b ha hb => by rw [map_add, map_add, ha, hb])
    (fun a x h => by rw [hf.smul, hg.smul, h])

theorem coordinate_exists (K : Subgroup G) :
    ∃ π : integral K →+ Ab K, Invariant π ∧ ∀ x : K, π (delta ZCoeff K x) = ab x := by
  let ε : (ZCoeff.{u})[G] →+* ℤ :=
    ULift.ringEquiv.toRingHom.comp (augmentation ZCoeff G)
  let _ : Module (ZCoeff.{u})[G] (Ab K) := Module.compHom (Ab K) ε
  have ht (g : G) (x : Ab K) : unitVec ZCoeff g • x = x := by
    change (augmentation ZCoeff G (unitVec ZCoeff g)).down • x = x
    rw [augmentation_unitVec]
    exact one_smul ℤ x
  let d : Displacement ZCoeff K (Ab K) :=
    ⟨ab, fun a b => by rw [ab_mul, ht]⟩
  refine ⟨d.lift.toAddMonoidHom, ?_, d.lift_delta⟩
  intro g x
  change d.lift (unitVec ZCoeff g • x) = d.lift x
  rw [map_smul, ht]

theorem Invariant.factor {f : integral K →+ M} (hf : Invariant f)
    {π : integral K →+ Ab K} (hπ : Invariant π)
    (hδ : ∀ x : K, π (delta ZCoeff K x) = ab x) :
    ∃ F : Ab K →+ M, f = F.comp π := by
  let g : K →* Multiplicative M := MonoidHom.mk'
    (fun x => Multiplicative.ofAdd (f (delta ZCoeff K x))) (by
      intro x y
      apply Multiplicative.toAdd.injective
      change f (delta ZCoeff K (x * y)) = f (delta ZCoeff K x) + f (delta ZCoeff K y)
      rw [delta_mul, map_add, hf _])
  refine ⟨abHomEquiv K M g, invariant_ext hf ?_ ?_⟩
  · intro a x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hπ _]
  · intro x
    rw [AddMonoidHom.comp_apply, hδ, abHomEquiv_apply]
    rfl

theorem Step.onIdeal_coordinate (s : Step K H)
    {π : integral K →+ Ab K} (hπ : Invariant π)
    (hδ : ∀ x : K, π (delta ZCoeff K x) = ab x) (x : integral K) :
    π (s.onIdeal ZCoeff x) = s.abShift (π x) := by
  have he : π.comp (s.onIdeal ZCoeff).toAddMonoidHom = s.abShift.comp π := by
    apply invariant_ext
    · intro g z
      change π (s.onIdeal ZCoeff (unitVec ZCoeff g • z)) = π (s.onIdeal ZCoeff z)
      rw [map_smul, hπ _]
    · intro g z
      exact congrArg s.abShift (hπ g z)
    · intro y
      change π (s.onIdeal ZCoeff (delta ZCoeff K y)) = s.abShift (π (delta ZCoeff K y))
      rw [s.onIdeal_delta, hπ _, hδ, hδ, s.abShift_ab]
  exact DFunLike.congr_fun he x

theorem Step.kill_invariants (s : Step K H) (h : s.NoFixed) (x : integral K)
    (hx : ∀ π : integral K →+ Ab K, Invariant π → π (s.relation ZCoeff x).1 = 0)
    (f : integral K →+ M) (hf : Invariant f) : f x = 0 := by
  obtain ⟨π,hπ,hδ⟩ := coordinate_exists K
  have he := hx π hπ
  rw [s.relation_fst, map_sub, s.onIdeal_coordinate hπ hδ, sub_eq_zero] at he
  obtain ⟨F, rfl⟩ := hf.factor hπ hδ
  rw [AddMonoidHom.comp_apply, h _ he, map_zero]

end Parafree.Relative
