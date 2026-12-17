module

public import Parafree.HmlDerived
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
public import Parafree.HmlChange
public import Parafree.HmlHigher
public import Parafree.HmlMain
public import Parafree.HmlFreeRank
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Splitting the third differential under a dimension bound
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open groupHomology

universe u v w z

section
variable {C : Type u} [Category.{v} C]

def Regular {X Y : C} (d : X ⟶ Y) : Prop := ∃ s : Y ⟶ X, d ≫ s ≫ d = d

theorem Regular.across {A B D E : C} {f : A ⟶ B} {g : D ⟶ E}
    (i : A ≅ D) (j : B ≅ E) (h : i.hom ≫ g = f ≫ j.hom) (hg : Regular g) :
    Regular f := by
  obtain ⟨s,hs⟩ := hg
  have he : f = i.hom ≫ g ≫ j.inv := by
    rw [← assoc,h,assoc,Iso.hom_inv_id,comp_id]
  refine ⟨j.hom ≫ s ≫ i.inv,?_⟩
  rw [he]
  simp only [assoc,Iso.inv_hom_id_assoc]
  rw [← assoc g s,← assoc (g ≫ s) g,assoc g s g,hs]

theorem Regular.map {D : Type w} [Category.{z} D] (F : C ⥤ D)
    {A B : C} {f : A ⟶ B} (h : Regular f) : Regular (F.map f) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨F.map s,by rw [← F.map_comp,← F.map_comp,hs]⟩

end

theorem regular_boundary {C : Type u} [Category.{v} C] [Abelian C] {X : C}
    (R : ProjectiveResolution X) (hX : HasProjectiveDimensionLT X 3) :
    Regular (R.complex.d 3 2) := by
  obtain ⟨s,t,ht⟩ := contraction R hX 0
  let d := R.complex.d 3 2
  have he : (𝟙 _ - d ≫ s) ≫ d = 0 := by
    rw [← ht,assoc,R.complex.d_comp_d,comp_zero]
  rw [sub_comp,id_comp,assoc,sub_eq_zero] at he
  exact ⟨s,he.symm⟩

set_option backward.isDefEq.respectTransparency false in
theorem regular_bar {k G : Type u} [CommRing k] [Group G]
    (hd : HasProjectiveDimensionLT (Rep.trivial k G k) 3) (A : Rep.{u} k G) :
    Regular (d₃₂ A) := by
  classical
  apply Regular.across (chainsIso₃ A).symm (chainsIso₂ A).symm (eq_d₃₂_comp_inv A)
  let e := inhomogeneousChainsIso A
  apply Regular.across (HomologicalComplex.eval _ _ 3 |>.mapIso e)
    (HomologicalComplex.eval _ _ 2 |>.mapIso e) (e.hom.comm 3 2)
  exact Regular.map ((Rep.coinvariantsTensor k G).obj A) (regular_boundary (Rep.barResolution k G) hd)

end Parafree.Pro.Homology.Revised

end

/-!
## Freeness of integral second homology in cohomological dimension at most two
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open groupHomology Surface

theorem sub_free {W V : Type} [AddCommGroup W] [AddCommGroup V] [m : Module ℤ W]
    [Module ℤ V] [Module.Free ℤ V]
    (v : W →ₗ[ℤ] V) (hv : Function.Injective v) : Module.Free ℤ W := by
  have he : m = AddCommGroup.toIntModule W := Subsingleton.elim _ _
  subst m
  exact Kan.sub_free v hv

theorem free_quotient {V W D : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup D]
    [Module ℤ V] [Module ℤ D] [Module.Free ℤ V]
    (q : W →+ D) (hq : Function.Surjective q) (f : W →+ V)
    (hf : ∀ x, q x = 0 ↔ f x = 0) : Module.Free ℤ D := by
  let v := Coeff.descend q hq f (fun x => (hf x).mp)
  apply sub_free (Coeff.overZ v)
  change Function.Injective v
  intro x y he
  rw [← sub_eq_zero,← map_sub] at he
  obtain ⟨a,ha⟩ := hq (x-y)
  rw [← ha] at he
  exact sub_eq_zero.mp (ha.symm.trans ((hf a).mpr ((Coeff.descend_apply _ _ _ _ _).symm.trans he)))

set_option backward.isDefEq.respectTransparency false in
theorem free_second_module {G : Type} [Group G]
    (hd : HasProjectiveDimensionLT (Rep.trivial ℤ G ℤ) 3)
    (A : Rep.{0} ℤ G) [Module.Free ℤ A] : Module.Free ℤ (groupHomology A 2) := by
  obtain ⟨s,hs⟩ := regular_bar hd A
  let d := (d₃₂ A).hom
  let p : (G × G →₀ A) →+ (G × G →₀ A) :=
    AddMonoidHom.id _ - d.toAddMonoidHom.comp s.hom.toAddMonoidHom
  have hp (x : G × G →₀ A) : p x = 0 ↔ x ∈ boundaries₂ A := by
    change x - d (s.hom x) = 0 ↔ ∃ z, d z = x
    rw [sub_eq_zero]
    constructor
    · exact fun h => ⟨_,h.symm⟩
    · rintro ⟨z,rfl⟩
      exact (congrArg (fun h => h.hom z) hs).symm
  apply free_quotient (Coeff.pi₂ A) (Coeff.pi₂_surj A)
    (p.comp (cycles₂ A).subtype.toAddMonoidHom)
  exact fun x => (Coeff.pi₂_kernel x).trans (hp x.val).symm

theorem free_second {G : Type} [Group G] (hd : HasProjectiveDimensionLT (trivial ℤ G) 3) :
    Module.Free ℤ (second ℤ G) := free_second_module hd (trivial ℤ G)

end Parafree.Pro.Homology.Revised

end

/-!
## Restriction and a single sufficient projective-dimension bound for Theorem A
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised

open CategoryTheory CategoryTheory.Limits Bounds Surface

universe u

variable {G k : Type u} [Group G] [CommRing k]

theorem restrict_pd (U : Subgroup G) (X : Rep.{u} k G) {n : ℕ}
    (hn : HasProjectiveDimensionLT X (n+1)) :
    HasProjectiveDimensionLT (Rep.res U.subtype X) (n+1) := by
  let L := Rep.resFunctor.{u} (k := k) U.subtype
  induction n generalizing X with
  | zero =>
    have hp : Projective X := projective_iff_hasProjectiveDimensionLT_one.mpr hn
    exact projective_iff_hasProjectiveDimensionLT_one.mp (L.projective_obj X)
  | succ n ih =>
    let f := Projective.π X
    let S := ShortComplex.mk _ _ (kernel.condition f)
    have hs : S.ShortExact := { exact := ShortComplex.exact_kernel f }
    have hb : Projective S.X₂ := inferInstanceAs (Projective (Projective.over X))
    have ht : (S.map L).ShortExact := (Rep.shortExact_res _).mpr hs
    exact (ht.hasProjectiveDimensionLT_X₃_iff n (L.projective_obj S.X₂)).mpr
      (ih S.X₁ ((hs.hasProjectiveDimensionLT_X₃_iff n hb).mp hn))

theorem second_obstruction (h : Nontrivial (second k G)) :
    ¬ HasProjectiveDimensionLT (trivial k G) 2 := by
  intro hn
  let X := trivial k G
  let f := Projective.π X
  let S := ShortComplex.mk _ _ (kernel.condition f)
  have hs : S.ShortExact := { exact := ShortComplex.exact_kernel f }
  have hb : Projective S.X₂ := inferInstanceAs (Projective (Projective.over X))
  have ha := projective_iff_hasProjectiveDimensionLT_one.mpr
    ((hs.hasProjectiveDimensionLT_X₃_iff 0 hb).mp hn)
  have hz : Vanishes X 2 := Bounds.right hs (Bounds.projective S.X₁)
    (fun n h => Bounds.projective S.X₂ n (by omega))
  have hu : Subsingleton (second k G) := ModuleCat.subsingleton_of_isZero (hz 2 le_rfl)
  exact not_subsingleton _ hu

theorem subgroups_of_pd {G : Type} [Group G]
    (hd : HasProjectiveDimensionLT (trivial ℤ G) 3) (B : Subgroup G)
    (M : Rep.{0} ℤ B) (j : ℕ) (hj : 3 ≤ j) :
    Module.Free ℤ (second ℤ B) ∧ IsZero (groupHomology M j) := by
  have hb : HasProjectiveDimensionLT (trivial ℤ B) 3 := restrict_pd B _ hd
  exact ⟨free_second hb,vanishes_of_pd hb M j hj⟩

/-- All conclusions of Theorem A in ranks at least two reduce to the
single upper bound for the trivial integral representation of P. -/
theorem theoremA_of_pd (α : Type) [Nontrivial α]
    (hd : HasProjectiveDimensionLT (trivial ℤ (P α)) 3) :
    IsLeast {d : ℕ | HasProjectiveDimensionLT (trivial ℤ (P α)) (d+1)} 2 ∧
    IsLeast (dimensionBounds ℤ (P α)) 2 ∧
    Nonempty (second ℤ (P α) ≃ₗ[ℤ] ((ℕ → α) →₀ ℤ)) ∧
    ∀ B : Subgroup (P α), Module.Free ℤ (second ℤ B) ∧
      ∀ M : Rep.{0} ℤ B, Vanishes M 3 := by
  let _ := free_second hd
  refine ⟨⟨hd,?_⟩,hd_int α,Branches.rank_of_free α,fun B => ?_⟩
  · intro j hj
    change HasProjectiveDimensionLT _ (j+1) at hj
    by_contra! h
    exact second_obstruction (second_nontrivial_int α)
      (hasProjectiveDimensionLT_of_ge _ (j+1) _ (by omega))
  · have hb : HasProjectiveDimensionLT (trivial ℤ B) 3 := restrict_pd B _ hd
    exact ⟨free_second hb,vanishes_of_pd hb⟩

end Parafree.Pro.Homology.Revised

end
