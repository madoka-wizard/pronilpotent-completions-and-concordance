module

public import Parafree.HomologicalBounds
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.RepresentationTheory.Rep.Iso

/-!
# Transport exact sequences of group ring modules to representations
-/

@[expose] public section

noncomputable section

namespace Parafree.Bounds

open CategoryTheory CategoryTheory.Limits
open scoped MonoidAlgebra

universe u

variable (k G : Type u) [CommRing k] [Group G]

abbrev asRep (M : Type u) [AddCommGroup M] [Module k[G] M] : Rep.{u} k G :=
  Rep.ofModuleMonoidAlgebra.obj (ModuleCat.of k[G] M)

variable {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module k[G] M] [Module k[G] N] [Module k[G] P]

abbrev hom (f : M →ₗ[k[G]] N) : asRep k G M ⟶ asRep k G N :=
  Rep.ofModuleMonoidAlgebra.map (ModuleCat.ofHom f)

theorem projective_rep (M : Type u) [AddCommGroup M] [Module k[G] M]
    [Module.Projective k[G] M] : Projective (asRep k G M) := by
  let _ : Projective (ModuleCat.of k[G] M) :=
    (IsProjective.iff_projective (R := k[G]) M).mp inferInstance
  exact Functor.projective_obj Rep.ofModuleMonoidAlgebra (ModuleCat.of k[G] M)

abbrev seq (f : M →ₗ[k[G]] N) (g : N →ₗ[k[G]] P) (h : Function.Exact f g) :
    ShortComplex (Rep.{u} k G) :=
  (ModuleCat.shortComplexOfCompEqZero f g
    (LinearMap.ext fun x => (h (f x)).mpr ⟨x, rfl⟩)).map Rep.ofModuleMonoidAlgebra

theorem shortExact {f : M →ₗ[k[G]] N} {g : N →ₗ[k[G]] P}
    (h : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) :
    (seq k G f g h).ShortExact := by
  let S := ModuleCat.shortComplexOfCompEqZero f g
    (LinearMap.ext fun x => (h (f x)).mpr ⟨x, rfl⟩)
  exact (ModuleCat.shortComplex_shortExact S h hf hg).map_of_exact Rep.ofModuleMonoidAlgebra

def repRetract {i : M →ₗ[k[G]] N} {r : N →ₗ[k[G]] M} (h : Function.LeftInverse r i) :
    Retract (asRep k G M) (asRep k G N) :=
  (show Retract (ModuleCat.of k[G] M) (ModuleCat.of k[G] N) from
    ⟨ModuleCat.ofHom i, ModuleCat.ofHom r, by ext x; exact h x⟩).map
      Rep.ofModuleMonoidAlgebra

theorem sumExact :
    Function.Exact (LinearMap.inl k[G] M N) (LinearMap.snd k[G] M N) := by
  rintro ⟨x,y⟩
  change y = 0 ↔ ∃ z, (z,(0 : N)) = (x,y)
  exact ⟨fun h => ⟨x, by rw [h]⟩, fun ⟨_,h⟩ => (congrArg Prod.snd h).symm⟩

theorem sumShortExact (M N : Type u) [AddCommGroup M] [AddCommGroup N]
    [Module k[G] M] [Module k[G] N] :
    (seq k G (LinearMap.inl k[G] M N) (LinearMap.snd k[G] M N) (sumExact k G)).ShortExact :=
  shortExact k G (sumExact k G) (fun _ _ h => congrArg Prod.fst h) (fun y => ⟨(0,y), rfl⟩)

structure Controlled {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G) : Prop where
  dimension : HasProjectiveDimensionLT A 3
  homology : Vanishes A 2

theorem Controlled.of_retract {k G : Type u} [CommRing k] [Group G] {A B : Rep.{u} k G}
    (h : Controlled B) (r : Retract A B) : Controlled A :=
  let _ := h.dimension
  ⟨r.hasProjectiveDimensionLT 3, fun n hn => retract r n (h.homology n hn)⟩

theorem controlled_prod (hM : Controlled (asRep k G M)) (hN : Controlled (asRep k G N)) :
    Controlled (asRep k G (M × N)) := by
  have hs := sumShortExact k G M N
  exact ⟨hs.hasProjectiveDimensionLT_X₂ 3 hM.dimension hN.dimension,
    middle hs hM.homology hN.homology⟩

end Parafree.Bounds
