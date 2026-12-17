module

public import Parafree.HmlDeltaTensor
public import Parafree.HmlDeltaBase
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Acyclicity for a projective module in the coefficient variable
-/

noncomputable section

namespace Parafree.Adic.Delta

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Pro.Dimension Pro.Homology.Revised groupHomology Rep

variable {k G : Type u} [CommRing k] [Group G]

theorem underlying_projective (A : Rep.{u} k G) (h : Projective A) : Module.Projective k A := by
  let e := Rep.unitIso A
  have hx := (Bounds.module_projective_iff_rep k G A.ρ.asModule).mpr (Projective.of_iso e h)
  let U : Subgroup G := ⊤
  have hy := ground_projective U.subtype (restrict_projective U hx)
  let b := ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapIso e.symm).toLinearEquiv
  exact @Module.Projective.of_equiv' k _ _ _ _ _ _ _ hy b

theorem projective_zero (A : Rep.{u} k G) (h : Projective A) (n : ℕ) :
    IsZero (groupHomology A (n+1)) := by
  classical
  let e := (groupHomology.functor k G (n+1)).mapIso (λ_ A).symm ≪≫
    torIsoTensor (𝟙_ (Rep.{u} k G)) A (underlying_projective A h) (n+1)
  exact (Rep.isZero_Tor_succ_of_projective _ _ n).of_iso e

end Parafree.Adic.Delta

end

/-!
## Connecting homomorphisms for the permutation and restricted sequences
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open groupHomology Pro.Dimension
open scoped MonoidAlgebra TensorProduct

attribute [local instance 2100] Rep.hV2

variable {G X I : Type} [Group G] [MulAction G X]
open scoped Classical

variable {H : I → Subgroup G}


variable {S : ShortComplex (Rep.{0} ℤ G)}

theorem base_projective (G X : Type) [Group G] [MulAction G X] :
    Module.Projective ℤ (Rep.ofMulAction ℤ G X) := by
  let _ : Module.Free ℤ ℤ[X] := Module.Free.of_equiv
    (MonoidAlgebra.coeffLinearEquiv ℤ (M := X)).symm
  exact inferInstanceAs (Module.Projective ℤ ℤ[X])

theorem local_short (hs : S.ShortExact) (U : Subgroup G) :
    (localSeq S U).ShortExact := (Rep.shortExact_res _).mpr hs

theorem perm_short (X : Type) [MulAction G X] (hs : S.ShortExact) : (permSeq X S).ShortExact :=
  tensor_sequence (Rep.ofMulAction ℤ G X) (base_projective G X) hs

theorem local_mono (hs : S.ShortExact) (hp : Projective S.X₂) (U : Subgroup G) (n : ℕ) :
    Mono (groupHomology.δ (local_short hs U) (n+1) n rfl) :=
  mono_δ_of_isZero _ n (projective_zero _ ((Rep.resFunctor U.subtype).projective_obj S.X₂) n)

theorem perm_mono (X : Type) [MulAction G X] (hs : S.ShortExact) (hp : Projective S.X₂)
    (n : ℕ) : Mono (groupHomology.δ (perm_short X hs) (n+1) n rfl) := by
  have hh := preserves_projective (Rep.ofMulAction ℤ G X) (base_projective G X)
  exact mono_δ_of_isZero _ n
    (projective_zero _ ((tensorLeft (Rep.ofMulAction ℤ G X)).projective_obj S.X₂) n)

namespace SystemOfReps

variable (s : SystemOfReps G X I H)

theorem δ_comm (hs : S.ShortExact) (n : ℕ) (i : I) :
    s.corner S.X₃ (n+1) i ≫ groupHomology.δ (perm_short X hs) (n+1) n rfl =
      groupHomology.δ (local_short hs (H i)) (n+1) n rfl ≫ s.corner S.X₁ n i :=
  (HomologicalComplex.HomologySequence.δ_naturality (s.comparison S i)
    (map_chainsFunctor_shortExact (local_short hs (H i)))
    (map_chainsFunctor_shortExact (perm_short X hs)) (n+1) n rfl).symm

end SystemOfReps

end Parafree.Adic.Delta

end

/-!
## Shapiro's lemma with the orbit maps specified, by dimension shifting
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open groupHomology Pro.Dimension
open scoped MonoidAlgebra TensorProduct

attribute [local instance 2100] Rep.hV2

variable {G X I : Type} [Group G] [MulAction G X]
open scoped Classical

variable {H : I → Subgroup G}


namespace SystemOfReps

variable (s : SystemOfReps G X I H)

theorem shift {S : ShortComplex (Rep.{0} ℤ G)} (hs : S.ShortExact) (hp : Projective S.X₂)
    (n : ℕ) (ih : ∀ M, Function.Bijective (s.forward M n)) :
    Function.Bijective (s.forward S.X₃ (n+1)) := by
  refine compare_kernel (A := family H S.X₃ (n+1)) (B := family H S.X₁ n)
    (C := family H S.X₂ n)
    (fun i => groupHomology.δ (local_short hs (H i)) (n+1) n rfl)
    (fun i => (groupHomology.functor ℤ (H i) n).map ((Rep.resFunctor (H i).subtype).map S.f))
    (groupHomology.δ (perm_short X hs) (n+1) n rfl)
    ((groupHomology.functor ℤ G n).map (Rep.ofMulAction ℤ G X ◁ S.f))
    (s.corner S.X₃ (n+1)) (s.corner S.X₁ n) (s.corner S.X₂ n)
    (fun i => local_mono hs hp (H i) n) (perm_mono X hs hp n) ?_ ?_
    (s.δ_comm hs n) (s.corner_comm S.f n) (ih _) (ih _).1
  · intro i
    exact (ShortComplex.moduleCat_exact_iff _).mp
      (mapShortComplex₁_exact (local_short hs (H i)) (i := n+1) (j := n) rfl)
  · exact (mapShortComplex₁ (perm_short X hs) (i := n+1) (j := n) rfl).zero

/-- Shapiro in all degrees, simultaneously for all the orbits. The map in the statement
is defined on bar chains by the subgroup inclusion and the distinguished point. -/
theorem shapiro (M : Rep.{0} ℤ G) (n : ℕ) : Function.Bijective (s.forward M n) := by
  induction n generalizing M with
  | zero => exact s.at_zero M
  | succ n ih =>
    let f := Projective.π M
    let S := ShortComplex.mk _ _ (CategoryTheory.Limits.kernel.condition f)
    have hs : S.ShortExact := { exact := ShortComplex.exact_kernel f }
    exact s.shift hs (inferInstanceAs (Projective (Projective.over M))) n ih

end SystemOfReps

end Parafree.Adic.Delta

end

/-!
## The sum map after augmentation is induced by subgroup inclusions
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open groupHomology Pro.Dimension
open scoped MonoidAlgebra TensorProduct

attribute [local instance 2100] Rep.hV2

variable {G X I : Type} [Group G] [MulAction G X]
open scoped Classical

variable {H : I → Subgroup G}


abbrev induced (U : Subgroup G) (M : Rep.{0} ℤ G) (n : ℕ) :=
  groupHomology.map (B := M) U.subtype (𝟙 (Rep.res U.subtype M)) n

/-- The direct sum of the maps on homology induced by subgroup inclusions. -/
def inclusions (H : I → Subgroup G) (M : Rep.{0} ℤ G) (n : ℕ) :
    Direct (family H M n) →+ groupHomology M n :=
  combine (A := family H M n) (fun i => induced (H i) M n)

namespace SystemOfReps

variable (s : SystemOfReps G X I H) (M : Rep.{0} ℤ G) (n : ℕ)

theorem augment_corner (i : I) :
    s.corner M n i ≫ (groupHomology.functor ℤ G n).map (augment X M) = induced (H i) M n := by
  have he : s.enter M i ≫ (Rep.resFunctor (H i).subtype).map (augment X M) =
      𝟙 (Rep.res (H i).subtype M) := by
    ext x
    exact atom_augment (s.point i) M x
  exact (groupHomology.map_comp (B := Perm X M) (C := M) (H i).subtype (MonoidHom.id G)
    (s.enter M i) (augment X M) n).symm.trans
    (congrArg (fun u => groupHomology.map (B := M) (H i).subtype u n) he)

theorem augment_forward (v : Direct (family H M n)) :
    (groupHomology.functor ℤ G n).map (augment X M) (s.forward M n v) = inclusions H M n v := by
  let f : groupHomology (Perm X M) n →+ groupHomology M n :=
    ((groupHomology.functor ℤ G n).map (augment X M)).hom.toAddMonoidHom
  have he : f.comp (s.forward M n) = inclusions H M n := by
    apply DFinsupp.addHom_ext
    intro i u
    rw [AddMonoidHom.comp_apply,forward,combine_one]
    change f (s.corner M n i u) = _
    have hh := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (s.augment_corner M n i)) u
    exact hh.trans (combine_one (A := family H M n) (fun i => induced (H i) M n) i u).symm
  exact DFunLike.congr_fun he v

include s in
theorem transfer (h : Function.Injective ((groupHomology.functor ℤ G n).map (augment X M)) ∧
    (3 ≤ n → Function.Surjective ((groupHomology.functor ℤ G n).map (augment X M)))) :
    Function.Injective (inclusions H M n) ∧ (3 ≤ n → Function.Surjective (inclusions H M n)) := by
  have he : ⇑(inclusions H M n) =
      ((groupHomology.functor ℤ G n).map (augment X M) : _ → _) ∘ s.forward M n :=
    funext (fun x => (s.augment_forward M n x).symm)
  rw [he]
  exact ⟨h.1.comp (s.shapiro M n).1,fun hn => (h.2 hn).comp (s.shapiro M n).2⟩

end SystemOfReps

end Parafree.Adic.Delta

end
