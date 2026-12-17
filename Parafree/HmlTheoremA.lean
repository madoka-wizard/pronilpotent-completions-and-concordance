module

public import Parafree.HmlResolutionDimension
public import Parafree.HmlWeakAOne
public import Parafree.HmlDimensionTest
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Theorem A and the bouquet in Corollary A.1
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised

open Bounds CategoryTheory Surface

/-- All four assertions of Theorem A for a basis of any cardinality at least two. -/
theorem theoremA (α : Type) [Nontrivial α] :
    IsLeast {d : ℕ | HasProjectiveDimensionLT (trivial ℤ (P α)) (d+1)} 2 ∧
    IsLeast (dimensionBounds ℤ (P α)) 2 ∧
    Nonempty (second ℤ (P α) ≃ₗ[ℤ] ((ℕ → α) →₀ ℤ)) ∧
    ∀ B : Subgroup (P α), Module.Free ℤ (second ℤ B) ∧
      ∀ M : Rep.{0} ℤ B, Vanishes M 3 :=
  theoremA_of_pd α (Resolution.completion_pd α)

/-- One weak equivalence on Kan loop groups for the two indicated reduced spaces. -/
theorem corollaryA1 (α : Type) [Finite α] [Nontrivial α] :
    Kan.TwoSpheres.SameType (Kan.TwoSpheres.W Family.Bits) (Kan.Cells.orr α) :=
  Kan.TwoSpheres.bouquet_of_pd α (Resolution.completion_pd α)

end Parafree.Pro.Homology.Revised

end

/-!
## Relative dimension one and vanishing of higher Tor with arbitrary coefficients
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised

open Bounds CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open Surface groupHomology
open scoped MonoidAlgebra

universe u v w z

section
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type w} [Category.{z} D] [Abelian D]
  {X : C} (R : ProjectiveResolution X)

theorem mapped_two (F : C ⥤ D) [F.Additive] (hX : HasProjectiveDimensionLT X 2) :
    IsZero (((F.mapHomologicalComplex _).obj R.complex).homology 2) := by
  let a := R.π.f 0
  let d := R.complex.d 1 0
  let b := R.complex.d 2 1
  have he : (ShortComplex.mk _ _ (kernel.condition (R.π.f 0))).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  have ha : Projective (kernel a) := projective_iff_hasProjectiveDimensionLT_one.mpr
    ((he.hasProjectiveDimensionLT_X₃_iff 0 (R.projective 0)).mp hX)
  let q := kernel.lift a d R.complex_d_comp_π_f_zero
  have hq : Epi q := R.exact₀.epi_kernelLift
  let i := Projective.factorThru (𝟙 (kernel a)) q
  have hi : i ≫ q = 𝟙 _ := Projective.factorThru_comp _ _
  have hd : q ≫ kernel.ι a = d := kernel.lift_ι _ _ _
  have hb : b ≫ q = 0 := by
    rw [← cancel_mono (kernel.ι a),assoc,hd,zero_comp]
    exact R.complex.d_comp_d _ _ _
  have hz : (𝟙 _ - q ≫ i) ≫ d = 0 := by
    rw [← hd,← assoc,sub_comp,id_comp,assoc,hi,comp_id,sub_self,zero_comp]
  let s := (R.exact_succ 0).liftFromProjective _ hz
  have hs : s ≫ b = 𝟙 _ - q ≫ i := (R.exact_succ 0).liftFromProjective_comp _ hz
  have ht : (𝟙 _ - b ≫ s) ≫ b = 0 := by
    rw [sub_comp,id_comp,assoc,hs,comp_sub,comp_id,← assoc,hb,zero_comp,sub_zero,sub_self]
  let t := (R.exact_succ 1).liftFromProjective _ ht
  have he' : t ≫ R.complex.d 3 2 = 𝟙 _ - b ≫ s :=
    (R.exact_succ 1).liftFromProjective_comp _ ht
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 3 2 1 (by simp) (by simp)]
  apply exact_of_contraction _ (F.map s) (F.map t)
  change F.map t ≫ F.map (R.complex.d 3 2) =
    𝟙 (F.obj (R.complex.X 2)) - F.map b ≫ F.map s
  rw [← F.map_comp,he',F.map_sub,F.map_id,F.map_comp]

end

variable {k G : Type u} [CommRing k] [Group G]

theorem tor_of_one {Y : Rep.{u} k G} (h : HasProjectiveDimensionLT Y 2)
    (X : Rep.{u} k G) (n : ℕ) (hn : 2 ≤ n) : IsZero (((Rep.Tor k G n).obj X).obj Y) := by
  let R := projectiveResolution Y
  let F := (Rep.coinvariantsTensor k G).obj X
  rcases Nat.eq_or_lt_of_le hn with rfl|hl
  · exact (mapped_two R F h).of_iso (Rep.torIso X R 2)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n from hl)
  rw [add_comm]
  exact (mapped_resolution R F (hasProjectiveDimensionLT_of_ge Y 2 3 (by decide)) m).of_iso
    (Rep.torIso X R _)

theorem vanishes_of_one (h : HasProjectiveDimensionLT (Rep.trivial k G k) 2)
    (X : Rep.{u} k G) : Vanishes X 2 := by
  classical
  exact fun n hn => (tor_of_one h X n hn).of_iso (groupHomologyIsoTor X n)

end Parafree.Pro.Homology.Revised

end

/-!
## The zero and one generator cases and the homology bound for free groups
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised

open Bounds CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open Surface groupHomology
open scoped MonoidAlgebra

universe u v w z

theorem free_pd_one (k G : Type u) [CommRing k] [Group G] [IsFreeGroup G] :
    HasProjectiveDimensionLT (Rep.trivial k G k) 2 := by
  let _ := Relative.projective_ideal k (⊤ : Subgroup G)
  let _ := projective_rep k G (Relative.ideal k (⊤ : Subgroup G))
  let _ := projective_rep k G k[G]
  have hs := shortExact k G (Relative.exact_trivial k)
    (Relative.ideal k (⊤ : Subgroup G)).injective_subtype (Relative.toBase_surjective k G)
  have hb : HasProjectiveDimensionLT (asRep k G (Relative.Base k G)) 2 :=
    (hs.hasProjectiveDimensionLT_X₃_iff 0
      (show Projective (asRep k G k[G]) from inferInstance)).mpr
      (show HasProjectiveDimensionLT (asRep k G (Relative.ideal k (⊤ : Subgroup G))) 1
        from inferInstance)
  exact (baseIso k G).symm.retract.hasProjectiveDimensionLT 2

theorem first_ne {G : Type} [Group G] (χ : G →* Multiplicative ℤ) {x : G} (h : χ x ≠ 1) :
    ¬ IsZero (groupHomology (trivial ℤ G) 1) := by
  intro hz
  have ha : Orr.letter x = 0 := (ModuleCat.subsingleton_of_isZero hz).elim _ _
  have hb : ab x = 0 := by rw [← Orr.first_letter,ha,map_zero]
  have he : Abelianization.of x = 1 := congrArg Additive.toMul hb
  exact h ((Abelianization.lift_apply_of χ x).symm.trans
    ((congrArg (Abelianization.lift χ) he).trans (map_one _)))

theorem low_dimensions (α : Type) [Subsingleton α] :
    Function.Bijective (unit (FreeGroup α)) ∧
    IsLeast {d : ℕ | HasProjectiveDimensionLT (trivial ℤ (P α)) (d+1)} (Nat.card α) ∧
    IsLeast (dimensionBounds ℤ (P α)) (Nat.card α) := by
  have h := low_rank α
  let e : FreeGroup α ≃* P α := MulEquiv.ofBijective _ h
  refine ⟨h,?_⟩
  rcases isEmpty_or_nonempty α with ht|ht
  · have : Subsingleton (P α) := e.symm.injective.subsingleton
    have hc : Nat.card α = 0 := by simp
    rw [hc]
    refine ⟨⟨?_,fun _ _ => Nat.zero_le _⟩,⟨?_,fun _ _ => Nat.zero_le _⟩⟩
    · change HasProjectiveDimensionLT (Rep.trivial ℤ (P α) ℤ) 1
      infer_instance
    intro M j hj
    cases j with
    | zero => omega
    | succ j => exact isZero_groupHomology_succ_of_subsingleton M j
  rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,ht⟩]
  have : IsFreeGroup (P α) := IsFreeGroup.ofMulEquiv e
  have hp := free_pd_one ℤ (P α)
  let χ := (FreeGroup.lift (fun _ : α => Multiplicative.ofAdd (1 : ℤ))).comp e.symm.toMonoidHom
  obtain ⟨a⟩ := ht
  have hn := first_ne χ (x := e (FreeGroup.of a)) (by simp [χ])
  constructor
  · refine ⟨hp,?_⟩
    rintro (_|j) hj
    · have h₀ : Projective (trivial ℤ (P α)) :=
        projective_iff_hasProjectiveDimensionLT_one.mpr hj
      exact False.elim (hn (Bounds.projective _ 1 le_rfl))
    exact Nat.succ_pos _
  refine ⟨fun M j hj => vanishes_of_one hp M j hj,?_⟩
  rintro (_|j) hj
  · exact False.elim (hn (hj _ 1 (by decide)))
  exact Nat.succ_pos _

end Parafree.Pro.Homology.Revised

end
