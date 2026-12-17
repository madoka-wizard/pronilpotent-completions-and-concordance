module

public import Parafree.HmlWedgeSplit
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Injectivity in finite rank, including degrees zero and one
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Pro.Homology
open scoped TensorProduct Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L] [AddCommGroup V] {n : ℕ}

theorem compare_zero (G L : Type) [CommGroup G] [AddCommGroup L] :
    Function.Injective (compare G L 0) := by
  let v : Fin 0 → G := default
  have ha (x : ExtCoeff G L 0) : ∃ l : L, wedge v ⊗ₜ[ℤ] l = x := by
    refine ext_induction (P := fun y => ∃ l : L, wedge v ⊗ₜ[ℤ] l = y)
      ⟨0,TensorProduct.tmul_zero _ _⟩ ?_ ?_ x
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨a+b,TensorProduct.tmul_add _ _ _⟩
    · intro w l
      exact ⟨l,by rw [show v = w from Subsingleton.elim _ _]⟩
  intro x y he
  obtain ⟨a,rfl⟩ := ha x
  obtain ⟨b,rfl⟩ := ha y
  rw [compare_wedge,compare_wedge,symbol_zero,symbol_zero] at he
  rw [(seed_bijective G L).1 he]

theorem compare_small [Subsingleton G] (n : ℕ) :
    Function.Injective (compare G L n) := by
  cases n with
  | zero => exact compare_zero _ _
  | succ n =>
    have hz (x : ExtCoeff G L (n+1)) : x = 0 := by
      refine ext_induction (P := fun y => y = 0) rfl
        (fun _ _ h h' => by rw [h,h',add_zero]) ?_ x
      intro v l
      have hv : wedge v = 0 :=
        (exteriorPower.ιMulti ℤ (n+1)).map_coord_zero 0 (Subsingleton.elim _ _)
      rw [hv,TensorProduct.zero_tmul]
    exact fun x y _ => (hz x).trans (hz y).symm

theorem compare_step {χ : G →* Multiplicative ℤ} (s : Splitting χ)
    (ih : ∀ n : ℕ, Function.Injective (compare χ.ker L n)) (n : ℕ) :
    Function.Injective (compare G L n) := by
  cases n with
  | zero => exact compare_zero _ _
  | succ n =>
    intro x y he
    obtain ⟨a,b,rfl⟩ := split_form s x
    obtain ⟨c,d,rfl⟩ := split_form s y
    rw [compare_split,compare_split] at he
    have hh := (join_bijective s L n).1 he
    rw [ih (n+1) (congrArg Prod.fst hh),ih n (congrArg Prod.snd hh)]

theorem compare_fg [Group.FG G] (ht : NoFiniteSubgroups G) (L : Type) [AddCommGroup L] :
    ∀ n, Function.Injective (compare G L n) :=
  rank_induction (fun C _ => ∀ n, Function.Injective (compare C L n))
    (fun _ _ _ => compare_small) (fun _ _ _ => compare_step) ht

end Parafree.Adic.Bar

end

/-!
## Descent to finite rank for elements of a tensor exterior power
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Pro.Homology
open scoped TensorProduct Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L] [AddCommGroup V] {n : ℕ}

def Supported (x : ExtCoeff G L n) : Prop :=
  ∃ U : Subgroup G, U.FG ∧ ∃ a : ExtCoeff U L n, induced U.subtype L n a = x

theorem supported_add (x y : ExtCoeff G L n) (hx : Supported x) (hy : Supported y) :
    Supported (x+y) := by
  obtain ⟨U,hu,a,rfl⟩ := hx
  obtain ⟨V,hv,b,rfl⟩ := hy
  let W := U ⊔ V
  have i : U ≤ W := le_sup_left
  have j : V ≤ W := le_sup_right
  refine ⟨W,hu.sup hv, induced (Subgroup.inclusion i) L n a +
    induced (Subgroup.inclusion j) L n b,?_⟩
  rw [map_add,induced_comp,induced_comp]
  rfl

theorem supported_atom (v : Fin n → G) (l : L) : Supported (wedge v ⊗ₜ[ℤ] l) := by
  let S := Finset.univ.image v
  let U := Subgroup.closure (S : Set G)
  have hv : ∀ i, v i ∈ U := fun i =>
    Subgroup.subset_closure (Finset.mem_image_of_mem v (Finset.mem_univ _))
  let w : Fin n → U := fun i => ⟨v i,hv i⟩
  refine ⟨U,⟨S,rfl⟩,wedge w ⊗ₜ[ℤ] l,?_⟩
  rw [induced_atom]
  rfl

theorem supported_ext (x : ExtCoeff G L n) : Supported x :=
  ext_induction (P := Supported) ⟨⊥,⟨∅,by simp⟩,0,map_zero _⟩ supported_add supported_atom x

theorem compare_one_to_one (ht : NoFiniteSubgroups G) (L : Type) [AddCommGroup L] (n : ℕ) :
    Function.Injective (compare G L n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨U,hu,a,rfl⟩ := supported_ext x
  rw [natural] at hx
  obtain ⟨V,hv,i,hi⟩ := local_relation U hu _ hx
  let _ := (Group.fg_iff_subgroup_fg _).mpr hv
  rw [← natural] at hi
  have hz : induced (Subgroup.inclusion i) L n a = 0 :=
    compare_fg (ht.of_injective _ V.subtype_injective) L n (hi.trans (map_zero _).symm)
  have hw := induced_comp V.subtype (Subgroup.inclusion i) a
  rw [hz,map_zero] at hw
  exact hw.symm

theorem compare_bijective (ht : NoFiniteSubgroups G) (L : Type) [AddCommGroup L] (n : ℕ) :
    Function.Bijective (compare G L n) :=
  ⟨compare_one_to_one ht L n, compare_onto ht L n⟩

end Parafree.Adic.Bar

end

/-!
## Formula (18) for all torsion-free abelian groups
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Pro.Homology
open scoped TensorProduct Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L] [AddCommGroup V] {n : ℕ}

/-- The inverse sends a bar symbol to its oriented exterior product. -/
def coefficients (ht : NoFiniteSubgroups G) (L : Type) [AddCommGroup L] (n : ℕ) :
    Hom G L n ≃ₗ[ℤ] ExtCoeff G L n :=
  (LinearEquiv.ofBijective (compare G L n) (compare_bijective ht L n)).symm

theorem coefficients_symbol (ht : NoFiniteSubgroups G) (v : Fin n → G) (l : L) :
    coefficients ht L n (symbol G L n v l) = wedge v ⊗ₜ[ℤ] l := by
  rw [← compare_wedge]
  exact (coefficients ht L n).apply_symm_apply _

def integralIso (ht : NoFiniteSubgroups G) (n : ℕ) :
    Hom G ℤ n ≃ₗ[ℤ] Exterior G n :=
  (coefficients ht ℤ n).trans (TensorProduct.rid ℤ _)

theorem integral_symbol (ht : NoFiniteSubgroups G) (v : Fin n → G) :
    integralIso ht n (symbol G ℤ n v 1) = wedge v := by
  erw [integralIso,LinearEquiv.trans_apply,coefficients_symbol,TensorProduct.rid_tmul,one_smul]

theorem formula18 (ht : NoFiniteSubgroups G) (L : Type) [AddCommGroup L] (n : ℕ) :
    Nonempty (Hom G ℤ n ≃ₗ[ℤ] Exterior G n) ∧
      Nonempty (Hom G L n ≃ₗ[ℤ] (Exterior G n ⊗[ℤ] L)) :=
  ⟨⟨integralIso ht n⟩,⟨coefficients ht L n⟩⟩

end Parafree.Adic.Bar

end
