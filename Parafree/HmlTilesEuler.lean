module

public import Parafree.HmlTilesAction
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Parafree.HmlSurface
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Rank accounting for the low-degree homology sequence
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Tiles

open CategoryTheory CategoryTheory.Limits Module groupHomology
open Adic Adic.Delta

section
variable {R : Type} [Ring R] [HasRankNullity.{0} R] [StrongRankCondition R]
variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module R A] [Module R B] [Module R C] [Module R D]

theorem four [Module.Finite R B] [Module.Finite R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : C →ₗ[R] D)
    (hi : Function.Injective f) (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hs : Function.Surjective h) :
    finrank R A + finrank R C = finrank R B + finrank R D := by
  have he : g.ker = f.range := SetLike.ext fun x => hfg x
  have he' : h.ker = g.range := SetLike.ext fun x => hgh x
  have hb := g.ker.finrank_quotient_add_finrank
  have hc := h.ker.finrank_quotient_add_finrank
  rw [g.quotKerEquivRange.finrank_eq,he,LinearMap.finrank_range_of_inj hi] at hb
  rw [(h.quotKerEquivOfSurjective hs).finrank_eq,he'] at hc
  omega

end

theorem finite_rank_zero {R : Type} [Ring R] [Infinite R] (A : Type) [AddCommGroup A] [Module R A] [Finite A] :
    finrank R A = 0 := by
  apply Module.finrank_eq_zero_of_not_faithfulSMul
  intro h
  have hi : Function.Injective (fun n : R => fun a : A => n • a) :=
    fun x y hxy => eq_of_smul_eq_smul (α := A) (congrFun hxy)
  let _ := Finite.of_injective _ hi
  exact not_finite R

theorem exact_maps {S : ShortComplex (ModuleCat.{0} ℤ)} (hs : S.Exact) :
    Function.Exact S.f.hom S.g.hom := by
  intro x
  constructor
  · exact (ShortComplex.moduleCat_exact_iff S).mp hs x
  rintro ⟨z,rfl⟩
  change S.g (S.f z) = 0
  rw [← ModuleCat.comp_apply,S.zero]
  rfl

variable {K : Type} [Group K] {S : ShortComplex (Rep.{0} ℤ K)}

abbrev low {X Y : Rep.{0} ℤ K} (f : X ⟶ Y) := (groupHomology.functor ℤ K 0).map f

theorem low_onto (hs : S.ShortExact) : Function.Surjective (low S.g) := by
  apply (ModuleCat.epi_iff_surjective _).mp
  let _ := hs.epi_g
  exact epi_map_0_of_epi _

theorem rank_sequence (hs : S.ShortExact) (hp : CategoryTheory.Projective S.X₂)
    [Module.Finite ℤ (groupHomology S.X₁ 0)] [Module.Finite ℤ (groupHomology S.X₂ 0)] :
    finrank ℤ (groupHomology S.X₃ 1) + finrank ℤ (groupHomology S.X₂ 0) =
    finrank ℤ (groupHomology S.X₁ 0) + finrank ℤ (groupHomology S.X₃ 0) :=
  four (groupHomology.δ hs 1 0 rfl).hom (low S.f).hom (low S.g).hom
    ((ModuleCat.mono_iff_injective _).mp (mono_δ_of_isZero hs 0 (projective_zero _ hp 0)))
    (exact_maps (mapShortComplex₁_exact hs (i := 1) (j := 0) rfl))
    (exact_maps (mapShortComplex₂_exact hs 0))
    (low_onto hs)

end Parafree.Pro.Homology.Revised.Tiles

end

/-!
## Integral second homology of a free cocompact action on a product of trees
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Tiles

open Adic Adic.Delta CategoryTheory CategoryTheory.Limits
open scoped MonoidAlgebra

variable {V W : Type} (T : RootedTree V) (U : RootedTree W)
variable {K : Type} [Group K] [MulAction K V] [MulAction K W]
  [MulAction K T.Edge] [MulAction K U.Edge] (hT : T.Compatible K) (hU : U.Compatible K)

open Module groupHomology

theorem finite_coinvariants (K X : Type) [Group K] [MulAction K X] [Finite (O K X)] :
    Module.Finite ℤ (Coinv K X) :=
  Module.Finite.of_surjective (orbitCoordinates K X).symm.toLinearMap
    (orbitCoordinates K X).symm.surjective

theorem rank_trivial (K : Type) [Group K] :
    finrank ℤ (groupHomology (Surface.trivial ℤ K) 0) = 1 := by
  let e : groupHomology (Surface.trivial ℤ K) 0 ≃ₗ[ℤ] ℤ :=
    (H0IsoOfIsTrivial _).toLinearEquiv
  rw [e.finrank_eq,Module.finrank_self]

variable (h₀ : Free K (V × W)) (h₁ : Free K (Line T U))

abbrev Reduced (K X : Type) [Group K] [MulAction K X] := groupHomology (Delta.D K X) 1

def dimShift (h₀ : Free K (V × W)) :
    Surface.second ℤ K ≃ₗ[ℤ] Reduced K (V × W) := by
  let _ : Nonempty (V × W) := ⟨(T.root,U.root)⟩
  let hs := exact_sequence K (V × W)
  let _ := isIso_δ_of_isZero hs 1 (acyclic h₀ 1) (acyclic h₀ 0)
  exact (asIso (groupHomology.δ hs 2 1 rfl)).toLinearEquiv

def inject (hT : T.Compatible K) (hU : U.Compatible K) (h₀ : Free K (V × W)) :
    Surface.second ℤ K →ₗ[ℤ] Coinv K (Square T U) :=
  (groupHomology.δ (cellular_exact T U hT hU) 1 0 rfl).hom.comp
    (dimShift T U h₀).toLinearMap

include h₁ in
theorem injective : Function.Injective (inject T U hT hU h₀) :=
  ((ModuleCat.mono_iff_injective _).mp
    (mono_δ_of_isZero (cellular_exact T U hT hU) 0 (acyclic h₁ 0))).comp
      (dimShift T U h₀).injective

include hT hU h₀ h₁ in
theorem integral_free : Module.Free ℤ (Surface.second ℤ K) := by
  let _ := Module.Free.of_equiv (orbitCoordinates K (Square T U)).symm
  exact sub_free (inject T U hT hU h₀) (injective T U hT hU h₀ h₁)

variable [Finite (O K (V × W))] [Finite (O K (Line T U))] [Finite (O K (Square T U))]

omit [Finite (O K (V × W))] [Finite (O K (Line T U))] in
include hT hU h₀ h₁ in
theorem integral_finite : Module.Finite ℤ (Surface.second ℤ K) := by
  let _ := finite_coinvariants K (Square T U)
  exact Module.Finite.of_injective (inject T U hT hU h₀) (injective T U hT hU h₀ h₁)

set_option maxHeartbeats 280000 in
include hT hU h₀ h₁ in
theorem euler [Finite (groupHomology (Surface.trivial ℤ K) 1)] :
    finrank ℤ (Surface.second ℤ K) + Nat.card (O K (Line T U)) + 1 =
    Nat.card (O K (Square T U)) + Nat.card (O K (V × W)) := by
  let _ : Nonempty (V × W) := ⟨(T.root,U.root)⟩
  let fv := finite_coinvariants K (V × W)
  let fe := finite_coinvariants K (Line T U)
  let fs := finite_coinvariants K (Square T U)
  let sc := cellular_exact T U hT hU
  let fd : Module.Finite ℤ (groupHomology (Delta.D K (V × W)) 0) :=
    Module.Finite.of_surjective (hM := fe) (low (cellular T U hT hU).g).hom (low_onto sc)
  have he := @rank_sequence K _ (cellular T U hT hU) sc (projective h₁) fs fe
  have ha := @rank_sequence K _ (Delta.sequence K (V × W)) (exact_sequence K (V × W))
    (projective h₀) fd fv
  dsimp only [cellular] at he
  dsimp only [Delta.sequence] at ha
  have hh := rank_trivial K
  have ht := finite_rank_zero (R := ℤ) (groupHomology (Surface.trivial ℤ K) 1)
  have hc := (dimShift T U h₀).finrank_eq
  have h0 := rank_orbits K (V × W)
  have h1 := rank_orbits K (Line T U)
  have h2 := rank_orbits K (Square T U)
  erw [← hc,h1,h2] at he
  erw [ht,h0,hh,zero_add] at ha
  exact (congrArg (· + 1) he).trans ((Nat.add_assoc _ _ _).trans (congrArg (_ + ·) ha.symm))

end Parafree.Pro.Homology.Revised.Tiles

end
