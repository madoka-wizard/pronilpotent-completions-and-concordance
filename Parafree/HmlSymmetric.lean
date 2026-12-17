module

public import Parafree.HmlTriangular
import Lean.Elab.Tactic.Omega

/-!
# Invariants of the tensor flip on a free abelian group
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Whitehead

open scoped TensorProduct

variable {A B I : Type} [AddCommGroup A] [AddCommGroup B]

abbrev T (A : Type) [AddCommGroup A] := A ⊗[ℤ] A

abbrev swap (A : Type) [AddCommGroup A] := TensorProduct.comm ℤ A A

def square (x : A) : T A := x ⊗ₜ[ℤ] x

theorem square_quad (A : Type) [AddCommGroup A] : Quadratic (square (A := A)) :=
  quadratic_bilin (TensorProduct.mk ℤ A A)

def exchange (A : Type) [AddCommGroup A] : T A →ₗ[ℤ] T A :=
  Coeff.overZ (swap A).toLinearMap.toAddMonoidHom

def fixed (A : Type) [AddCommGroup A] : Submodule ℤ (T A) :=
  LinearMap.ker ((exchange A) - LinearMap.id)

theorem mem_fixed (x : T A) : x ∈ fixed A ↔ swap A x = x :=
  sub_eq_zero

def canonical (A : Type) [AddCommGroup A] : Gamma A →ₗ[ℤ] T A := lift (square_quad A)

theorem canonical_gamma (x : A) : canonical A (gamma x) = square x := lift_gamma _ _

theorem range_fixed (A : Type) [AddCommGroup A] : LinearMap.range (canonical A) ≤ fixed A := by
  rintro _ ⟨x,rfl⟩
  have he : (exchange A).comp (canonical A) = canonical A := by
    apply gamma_ext
    intro a
    change swap A (canonical A (gamma a)) = _
    rw [canonical_gamma]
    rfl
  exact (mem_fixed _).mpr (DFunLike.congr_fun he x)

theorem skew (f : T A →ₗ[ℤ] B) (hf : ∀ a, f (square a) = 0) (x y : A) :
    f (y ⊗ₜ[ℤ] x) = -f (x ⊗ₜ[ℤ] y) := by
  have hx := hf (x+y)
  rw [square,TensorProduct.add_tmul,TensorProduct.tmul_add,TensorProduct.tmul_add,
    map_add,map_add,map_add,show f (x ⊗ₜ[ℤ] x) = 0 from hf x,
    show f (y ⊗ₜ[ℤ] y) = 0 from hf y,zero_add,add_zero] at hx
  exact eq_neg_of_add_eq_zero_right hx

/-- An alternating form in a free group factors through 1 - swap.
Using this with the quotient by squares avoids division by two. -/
theorem alternating [LinearOrder I] (b : Module.Basis I ℤ A)
    (f : T A →ₗ[ℤ] B) (hf : ∀ a, f (square a) = 0) :
    ∃ g : T A →ₗ[ℤ] B, f = g - g.comp (exchange A) := by
  let c := b.tensorProduct b
  let v : I × I → B := fun z => if z.1 < z.2 then f (c z) else 0
  let g := c.constr ℤ v
  refine ⟨g,c.ext ?_⟩
  rintro ⟨i,j⟩
  have he : swap A (c (i,j)) = c (j,i) := by
    rw [show c = b.tensorProduct b from rfl,Module.Basis.tensorProduct_apply,
      Module.Basis.tensorProduct_apply]
    rfl
  change f (c (i,j)) = g (c (i,j)) - g (swap A (c (i,j)))
  rw [he,show g = c.constr ℤ v from rfl,c.constr_basis,c.constr_basis]
  rcases lt_trichotomy i j with hij|hij|hij
  · simp [v,hij,hij.not_gt]
  · subst j
    simp [v,c]
    exact hf _
  · simp only [v,hij,hij.not_gt,if_false,if_true,zero_sub,c,Module.Basis.tensorProduct_apply]
    exact skew f hf _ _

theorem free_fixed [LinearOrder I] (b : Module.Basis I ℤ A) (x : T A)
    (hx : swap A x = x) : x ∈ LinearMap.range (canonical A) := by
  let L := LinearMap.range (canonical A)
  obtain ⟨g,hg⟩ := alternating b L.mkQ (fun a =>
    (Submodule.Quotient.mk_eq_zero L).mpr ⟨gamma a,canonical_gamma a⟩)
  apply (Submodule.Quotient.mk_eq_zero L).mp
  change L.mkQ x = 0
  rw [hg,LinearMap.sub_apply,LinearMap.comp_apply]
  change g x - g (swap A x) = 0
  rw [hx,sub_self]

end Parafree.Pro.Homology.Whitehead
