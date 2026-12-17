module

public import Parafree.HmlTilesBoundary
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Algebra.Group.Action.Prod
public import Parafree.HmlDeltaPermutation
public import Parafree.HmlDeltaShapiro
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Equivariance and the short exact sequence of edge and square modules
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Tiles

open Adic Adic.Delta CategoryTheory CategoryTheory.Limits
open scoped MonoidAlgebra

variable {V W : Type} (T : RootedTree V) (U : RootedTree W)
variable {K : Type} [Group K] [MulAction K V] [MulAction K W]
  [MulAction K T.Edge] [MulAction K U.Edge] (hT : T.Compatible K) (hU : U.Compatible K)

theorem rho_pt {X : Type} [MulAction K X] (g : K) (x : X) :
    (Rep.ofMulAction ℤ K X).ρ g (pt x) = pt (g • x) :=
  Representation.ofMulAction_single _ _ _

attribute [local instance 2100] Rep.hV2

def equivariant {X : Type} [MulAction K X] (R : Rep.{0} ℤ K) (f : ℤ[X] →ₗ[ℤ] R)
    (h : ∀ (g : K) (x : X), f (pt (g • x)) = R.ρ g (f (pt x))) :
    Rep.ofMulAction ℤ K X ⟶ R :=
  Rep.ofHom ⟨f,fun g => by
    apply LinearMap.ext
    intro v
    change f ((Rep.ofMulAction ℤ K X).ρ g v) = R.ρ g (f v)
    refine pt_span (P := fun w => f ((Rep.ofMulAction ℤ K X).ρ g w) = R.ρ g (f w))
      ?_ ?_ ?_ ?_ v
    · simp
    · intro x;rw [rho_pt,h]
    · intro a b ha hb;rw [map_add,map_add,map_add,map_add,ha,hb]
    · intro n a ha;rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,ha]⟩

theorem rho_h (g : K) (e : T.Edge) (y : W) :
    (Rep.ofMulAction ℤ K (Line T U)).ρ g (horiz T U e y) =
      horiz T U (g • e) (g • y) := rho_pt _ _

theorem rho_v (g : K) (x : V) (f : U.Edge) :
    (Rep.ofMulAction ℤ K (Line T U)).ρ g (vert T U x f) =
      vert T U (g • x) (g • f) := rho_pt _ _

def d₁ (hT : T.Compatible K) (hU : U.Compatible K) :
    Rep.ofMulAction ℤ K (Line T U) ⟶ D K (V × W) :=
  equivariant _ (boundary T U) (by
    intro g i
    rcases i with ⟨e,y⟩|⟨x,f⟩
    · change boundary T U (horiz T U (g • e) (g • y)) =
        (D K (V × W)).ρ g (boundary T U (horiz T U e y))
      rw [boundary_h,boundary_h,diff_action,hT.src_smul,hT.dst_smul]
      rfl
    change boundary T U (vert T U (g • x) (g • f)) =
      (D K (V × W)).ρ g (boundary T U (vert T U x f))
    rw [boundary_v,boundary_v,diff_action,hU.src_smul,hU.dst_smul]
    rfl)

def d₂ (hT : T.Compatible K) (hU : U.Compatible K) :
    Rep.ofMulAction ℤ K (Square T U) ⟶ Rep.ofMulAction ℤ K (Line T U) :=
  equivariant _ (border T U) (by
    rintro g ⟨e,f⟩
    change border T U (pt (g • e,g • f)) =
      (Rep.ofMulAction ℤ K (Line T U)).ρ g (border T U (pt (e,f)))
    rw [border_pt,border_pt,map_sub,map_sub,map_sub,rho_h,rho_h,rho_v,rho_v,
      hT.src_smul,hT.dst_smul,hU.src_smul,hU.dst_smul])

def cellular (hT : T.Compatible K) (hU : U.Compatible K) : ShortComplex (Rep.{0} ℤ K) :=
  ShortComplex.mk (d₂ T U hT hU) (d₁ T U hT hU) (by
    exact Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext (cycle T U))))

theorem cellular_exact : (cellular T U hT hU).ShortExact := by
  refine { exact := (Pro.Dimension.exact_at _).mpr (exact_at T U)
           mono_f := (Rep.mono_iff_injective _).mpr ?_
           epi_g := (Rep.epi_iff_surjective _).mpr (onto T U) }
  exact Function.LeftInverse.injective (f := border T U) (g := fill T U) (retract T U)

end Parafree.Pro.Homology.Revised.Tiles

end

/-!
## Projectivity for a free action on a basis
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Tiles

open Adic Adic.Delta CategoryTheory CategoryTheory.Limits MulAction
open scoped MonoidAlgebra

variable {K X I : Type} [Group K] [MulAction K X]

def Free (K X : Type) [Group K] [MulAction K X] :=
  ∀ (k : K) (x : X), k • x = x → k = 1

open Relative

theorem trivial_ideal (h : Free K X) (s : Reps K X I) (i : I) (v : ideal ℤ (s.U i)) :
    v.val = 0 := by
  refine ideal_induction ℤ (fun x : ideal ℤ (s.U i) => x.val = 0) ?_ rfl ?_ ?_ v
  · intro a
    have ha := h a.val (s.point i) (mem_stabilizer_iff.mp a.property)
    change unitVec ℤ a.val - 1 = 0
    rw [ha,unitVec_one,sub_self]
  · intro a b ha hb;rw [Submodule.coe_add,ha,hb,add_zero]
  · intro r a ha;rw [Submodule.coe_smul,ha,smul_zero]

theorem permutation_free (h : Free K X) (s : Reps K X I) :
    Function.Bijective s.present := by
  refine ⟨?_,s.present_onto⟩
  intro a b hab
  obtain ⟨z,hz⟩ := (s.exact_presentation (a-b)).mp (by rw [map_sub,hab,sub_self])
  apply sub_eq_zero.mp
  rw [← hz]
  apply Finsupp.ext
  intro i
  rw [s.place_apply,Finsupp.zero_apply]
  exact trivial_ideal h s i _

theorem projective (h : Free K X) : Projective (Rep.ofMulAction ℤ K X) := by
  obtain ⟨s⟩ := Reps.exists_reps K X
  have hp : Module.Projective ℤ[K] (Reps.Target K X) :=
    Module.Projective.of_equiv' (LinearEquiv.ofBijective s.present (permutation_free h s))
  have hs := (Bounds.module_projective_iff_rep ℤ K _).mp hp
  exact Projective.of_iso (Rep.unitIso (Rep.ofMulAction ℤ K X)).symm hs

theorem acyclic (h : Free K X) (n : ℕ) :
    IsZero (groupHomology (Rep.ofMulAction ℤ K X) (n+1)) :=
  projective_zero _ (projective h) _

end Parafree.Pro.Homology.Revised.Tiles

end

/-!
## Zeroth homology of a permutation module is free on the orbit set
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Tiles

open Adic Adic.Delta CategoryTheory CategoryTheory.Limits MulAction
open scoped MonoidAlgebra

variable {K X I : Type} [Group K] [MulAction K X]

open groupHomology Finsupp

abbrev O (K X : Type) [Group K] [MulAction K X] := orbitRel.Quotient K X
abbrev Coinv (K X : Type) [Group K] [MulAction K X] := groupHomology (Rep.ofMulAction ℤ K X) 0

variable (s : Reps K X I)

def record : ℤ[X] →ₗ[ℤ] (I →₀ ℤ) := Delta.eval (fun x => single (s.code x) 1)

theorem record_pt (x : X) : record s (pt x) = single (s.code x) 1 :=
  Delta.eval_pt _ _

theorem invariant (g : K) (z : ℤ[X]) :
    record s ((Rep.ofMulAction ℤ K X).ρ g z) = record s z := by
  refine pt_span (P := fun w => record s ((Rep.ofMulAction ℤ K X).ρ g w) = record s w)
    ?_ ?_ ?_ ?_ z
  · simp
  · intro x;rw [rho_pt,record_pt,record_pt,s.code_smul]
  · intro a b ha hb;rw [map_add,map_add,map_add,ha,hb]
  · intro n a ha;rw [map_smul,map_smul,map_smul,ha]

def count : Coinv K X →+ (I →₀ ℤ) :=
  h0lift (Rep.ofMulAction ℤ K X) (record s) (invariant s)

abbrev cls (K : Type) [Group K] [MulAction K X] (x : X) :=
  H0π (Rep.ofMulAction ℤ K X) (pt x)

theorem count_pt (x : X) : count s (cls K x) = single (s.code x) 1 :=
  (h0lift_apply (Rep.ofMulAction ℤ K X) (record s) (invariant s) (pt x)).trans (record_pt s x)

def represent : (I →₀ ℤ) →ₗ[ℤ] Coinv K X :=
  linearCombination ℤ (fun i => cls K (s.point i))

theorem represent_one (i : I) : represent s (single i 1) = cls K (s.point i) := by
  rw [represent,linearCombination_single]
  exact @one_smul ℤ (Coinv K X) _ (Module.toDistribMulAction.toMulAction) _

theorem represent_count (x : Coinv K X) : represent s (count s x) = x := by
  let q := H0π (Rep.ofMulAction ℤ K X)
  obtain ⟨z,rfl⟩ := h0_surj _ x
  refine pt_span (P := fun w => represent s (count s (q w)) = q w) ?_ ?_ ?_ ?_ z
  · simp
  · intro a
    change represent s (count s (cls K a)) = cls K a
    rw [count_pt,represent_one]
    have he := h0_move (Rep.ofMulAction ℤ K X) (s.move a) (pt (s.point (s.code a)))
    rw [rho_pt,s.hit] at he
    exact he.symm
  · intro a b ha hb;rw [map_add,map_add,map_add,ha,hb]
  · intro n a ha;rw [map_zsmul,map_zsmul,map_zsmul,ha]

theorem count_represent (x : I →₀ ℤ) : count s (represent s x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single i n =>
    have he : s.code (s.point i) = i := by simpa using s.at_point 1 i
    have hh : single i n = n • single i (1 : ℤ) := by simp [smul_single]
    rw [hh,map_zsmul,represent_one,map_zsmul,count_pt,he]

def coordinates : Coinv K X ≃ₗ[ℤ] (I →₀ ℤ) :=
  (AddEquiv.ofBijective (count s)
    ⟨Function.LeftInverse.injective (represent_count s),
     Function.RightInverse.surjective (count_represent s)⟩).toIntLinearEquiv

def orbitCoordinates (K X : Type) [Group K] [MulAction K X] :
    Coinv K X ≃ₗ[ℤ] (O K X →₀ ℤ) :=
  coordinates (Classical.choice (Reps.exists_reps K X))

theorem rank_orbits (K X : Type) [Group K] [MulAction K X] [Finite (O K X)] :
    Module.finrank ℤ (Coinv K X) = Nat.card (O K X) := by
  let _ := Fintype.ofFinite (O K X)
  rw [(orbitCoordinates K X).finrank_eq,Module.finrank_finsupp_self,Nat.card_eq_fintype_card]

end Parafree.Pro.Homology.Revised.Tiles

end
