module

public import Parafree.PairCharacters
public import Parafree.AffineTree
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Field.ZMod
import Lean.Elab.Tactic.Omega

/-!
# Lifting characters to crossed homomorphisms into a finite regular module
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {Q : Type u} [Group Q] {p : ℕ}

open MonoidAlgebra


def Cross {R : Type v} [Ring R] (τ : G →* R) (d : G → R) : Prop :=
  ∀ x y, d (x*y) = d x + τ x * d y

variable (p Q) [Fintype Q]

noncomputable def total (a : GroupRing Q p) : ZMod p := ∑ x, a.coeff x

noncomputable def baseVec (w : Cp p ≀ᵣ Q) : GroupRing Q p :=
  ofCoeff (Finsupp.equivFunOnFinite.symm (fun g => (w.left g).toAdd))

@[simp] theorem base_coeff (w : Cp p ≀ᵣ Q) (g : Q) :
    (baseVec Q p w).coeff g = (w.left g).toAdd := by simp [baseVec]

theorem base_mul (u v : Cp p ≀ᵣ Q) :
    baseVec Q p (u*v) = baseVec Q p u + regular Q p u.right * baseVec Q p v := by
  ext g
  simp [regular,RegularWreathProduct.mul_left,coeff_single_mul_apply]

noncomputable def totalHom : Cp p ≀ᵣ Q →* Cp p × Q where
  toFun w := (Multiplicative.ofAdd (total Q p (baseVec Q p w)),w.right)
  map_one' := by
    refine Prod.ext ?_ rfl
    apply Multiplicative.toAdd.injective
    simp [total]
  map_mul' u v := by
    refine Prod.ext ?_ rfl
    apply Multiplicative.toAdd.injective
    change total Q p (baseVec Q p (u*v)) = total Q p (baseVec Q p u) + total Q p (baseVec Q p v)
    simp only [total,base_coeff,RegularWreathProduct.mul_left,Pi.mul_apply,
      toAdd_mul,Finset.sum_add_distrib]
    exact congrArg (_ + ·) (Equiv.sum_comp (Equiv.mulLeft u.right⁻¹)
      (fun x => (v.left x).toAdd))

theorem total_onto : Function.Surjective (totalHom Q p) := by
  classical
  rintro ⟨a,y⟩
  let w : Cp p ≀ᵣ Q := ⟨fun g => if g = 1 then a else 1,y⟩
  refine ⟨w,Prod.ext ?_ rfl⟩
  apply Multiplicative.toAdd.injective
  change total Q p (baseVec Q p w) = a.toAdd
  simp [total,w,apply_ite]

variable {p Q}

theorem lift_cross (h : Lifts G p) (hp : p.Prime) (hq : IsPGroup p Q)
    (q : G →* Q) (χ : G →* Cp p) :
    ∃ d : G → GroupRing Q p, Cross ((regular Q p).comp q) d ∧
      ∀ g, total Q p (d g) = (χ g).toAdd := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hc : IsPGroup p (Cp p) :=
    IsPGroup.of_card (n := 1) (by rw [pow_one]
                                  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p))
  have hd := Wreath.isPGroup hc hq
  have hb : IsPGroup p (Cp p × Q) := hd.of_surjective _ (total_onto Q p)
  obtain ⟨s,hs⟩ := h _ _ hd hb (totalHom Q p) (total_onto Q p) (χ.prod q)
  have he (g : G) : (s g).right = q g :=
    congrArg Prod.snd (DFunLike.congr_fun hs g)
  refine ⟨fun x => baseVec Q p (s x),?_,fun g =>
    congrArg (fun z : Cp p × Q => z.1.toAdd) (DFunLike.congr_fun hs g)⟩
  intro x y
  dsimp only
  rw [map_mul,base_mul,he]
  rfl

end Parafree.Fractions
