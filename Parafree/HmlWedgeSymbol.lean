module

public import Parafree.HmlBarArbitrary
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The map from exterior powers to bar homology
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Pro.Homology
open scoped TensorProduct Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L] [AddCommGroup V] {n : ℕ}

abbrev Exterior (G : Type) [CommGroup G] (n : ℕ) := ⋀[ℤ]^n (Additive G)
abbrev ExtCoeff (G L : Type) [CommGroup G] [AddCommGroup L] (n : ℕ) :=
  Exterior G n ⊗[ℤ] L

def symbols (G L : Type) [CommGroup G] [AddCommGroup L] (n : ℕ) :
    (Additive G) [⋀^Fin n]→ₗ[ℤ] (L →+ Hom G L n) where
  toFun v := symbol G L n (Additive.toMul ∘ v)
  map_update_add' v i a b := by
    apply AddMonoidHom.ext
    intro l
    change symbol G L n (Additive.toMul ∘ Function.update v i (a+b)) l =
      symbol G L n (Additive.toMul ∘ Function.update v i a) l +
        symbol G L n (Additive.toMul ∘ Function.update v i b) l
    rename_i d
    have hd : d = instDecidableEqFin n := Subsingleton.elim _ _
    subst d
    simp only [Function.comp_update,toMul_add]
    exact symbol_mul (Additive.toMul ∘ v) i a.toMul b.toMul l
  map_update_smul' v i z a := by
    apply AddMonoidHom.ext
    intro l
    change symbol G L n (Additive.toMul ∘ Function.update v i (z • a)) l =
      z • symbol G L n (Additive.toMul ∘ Function.update v i a) l
    rename_i d
    have hd : d = instDecidableEqFin n := Subsingleton.elim _ _
    subst d
    simp only [Function.comp_update,toMul_zsmul]
    exact symbol_zpow (Additive.toMul ∘ v) i a.toMul z l
  map_eq_zero_of_eq' v i j he hne := by
    apply AddMonoidHom.ext
    exact fun l => symbol_repeat (Additive.toMul ∘ v) i j (congrArg Additive.toMul he) hne l

def compare (G L : Type) [CommGroup G] [AddCommGroup L] (n : ℕ) :
    ExtCoeff G L n →ₗ[ℤ] Hom G L n :=
  Coeff.overZ (TensorProduct.liftAddHom
    (exteriorPower.alternatingMapLinearEquiv (symbols G L n)).toAddMonoidHom (by
      intro r m l
      rw [LinearMap.toAddMonoidHom_coe, map_smul, map_zsmul]
      rfl))

def wedge (v : Fin n → G) : Exterior G n :=
  exteriorPower.ιMulti ℤ n (Additive.ofMul ∘ v)

theorem compare_wedge (v : Fin n → G) (l : L) :
    compare G L n (wedge v ⊗ₜ[ℤ] l) = symbol G L n v l := by
  unfold compare Coeff.overZ
  simp only [LinearMap.coe_mk, AddHom.coe_mk,TensorProduct.liftAddHom_tmul,
    LinearMap.toAddMonoidHom_coe, wedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

end Parafree.Adic.Bar

end

/-!
## Spanning by pure wedges and surjectivity
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Pro.Homology
open scoped TensorProduct Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L] [AddCommGroup V] {n : ℕ}

theorem span_wedge (S : Set (Additive G)) (hS : Submodule.span ℤ S = ⊤)
    {P : Exterior G n → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b)) (scale : ∀ z : ℤ, ∀ a, P a → P (z • a))
    (h : ∀ v, (∀ i, Additive.ofMul (v i) ∈ S) → P (wedge v)) (u : Exterior G n) : P u := by
  have hu : u ∈ Submodule.span ℤ ((exteriorPower.ιMulti ℤ n
      (M := Additive G)) '' {a | Set.range a ⊆ S}) := by
    rw [exteriorPower.ιMulti_span_of_span ℤ n _ hS];trivial
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v,hv,rfl⟩ := hy
    exact h (Additive.toMul ∘ v) (fun i => hv ⟨i,rfl⟩)
  | zero => exact zero
  | add a b _ _ ha hb => exact add a b ha hb
  | smul z a _ ha => exact scale z a ha

theorem ext_span (S : Set (Additive G)) (hS : Submodule.span ℤ S = ⊤)
    {P : ExtCoeff G L n → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (atoms : ∀ v, (∀ i, Additive.ofMul (v i) ∈ S) → ∀ l, P (wedge v ⊗ₜ[ℤ] l))
    (x : ExtCoeff G L n) : P x := by
  induction x using TensorProduct.induction_on with
  | zero => exact zero
  | add a b ha hb => exact add _ _ ha hb
  | tmul u l =>
    suffices h : ∀ l : L, P (u ⊗ₜ[ℤ] l) from h l
    refine span_wedge S hS (P := fun y => ∀ l : L, P (y ⊗ₜ[ℤ] l)) ?_ ?_ ?_ atoms u
    · intro l;rw [TensorProduct.zero_tmul];exact zero
    · intro a b ha hb l;rw [TensorProduct.add_tmul];exact add _ _ (ha l) (hb l)
    · intro z a ha l;rw [TensorProduct.smul_tmul];exact ha _

theorem ext_induction {P : ExtCoeff G L n → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b)) (atoms : ∀ v l, P (wedge v ⊗ₜ[ℤ] l))
    (x : ExtCoeff G L n) : P x :=
  ext_span Set.univ (by rw [Submodule.span_univ]) zero add (fun v _ => atoms v) x

theorem compare_onto (ht : NoFiniteSubgroups G) (L : Type) [AddCommGroup L] (n : ℕ) :
    Function.Surjective (compare G L n) := by
  intro x
  refine generate ht L n (fun y => ∃ a : ExtCoeff G L n, compare G L n a = y)
    ⟨0,map_zero _⟩ ?_ (fun v l => ⟨_,compare_wedge v l⟩) x
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨a+b,map_add _ _ _⟩

end Parafree.Adic.Bar

end

/-!
## Naturality in the abelian group
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Pro.Homology
open scoped TensorProduct Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L] [AddCommGroup V] {n : ℕ}

def induced (f : G →* H) (L : Type) [AddCommGroup L] (n : ℕ) :
    ExtCoeff G L n →ₗ[ℤ] ExtCoeff H L n :=
  (exteriorPower.map n (MonoidHom.toAdditive f).toIntLinearMap).rTensor L

theorem induced_atom (f : G →* H) (v : Fin n → G) (l : L) :
    induced f L n (wedge v ⊗ₜ[ℤ] l) = wedge (f ∘ v) ⊗ₜ[ℤ] l := by
  erw [induced,LinearMap.rTensor_tmul,wedge,wedge,exteriorPower.map_apply_ιMulti]
  rfl

theorem induced_comp {K : Type} [CommGroup K] (g : H →* K) (f : G →* H)
    (x : ExtCoeff G L n) : induced g L n (induced f L n x) = induced (g.comp f) L n x := by
  refine ext_induction (P := fun y => induced g L n (induced f L n y) = induced (g.comp f) L n y)
    (by simp) (fun _ _ h h' => by rw [map_add,map_add,map_add,h,h']) ?_ x
  intro v l
  rw [induced_atom,induced_atom,induced_atom]
  rfl

theorem natural (f : G →* H) (x : ExtCoeff G L n) :
    compare H L n (induced f L n x) = push f L n (compare G L n x) := by
  refine ext_induction (P := fun y => compare H L n (induced f L n y) =
    push f L n (compare G L n y)) (by simp)
    (fun _ _ h h' => by rw [map_add,map_add,map_add,map_add,h,h']) ?_ x
  intro v l
  rw [induced_atom,compare_wedge,compare_wedge,push_symbol]

end Parafree.Adic.Bar

end
