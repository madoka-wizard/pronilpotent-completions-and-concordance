module

public import Parafree.TowerLimit
import Lean.Elab.Tactic.Omega

/-!
# Detecting group-ring elements in finite p-quotients
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {p : ℕ}

open MonoidAlgebra


theorem detect_finset (hr : ResiduallyP G p) (S : Finset G) :
    ∃ (R : Type u) (_ : Group R) (_ : Finite R), IsPGroup p R ∧
      ∃ f : G →* R, Set.InjOn f (S : Set G) := by
  classical
  let I := {t : ↥S × ↥S // t.1.val ≠ t.2.val}
  have ex (i : I) := hr (i.val.1.val * i.val.2.val⁻¹) (mt mul_inv_eq_one.mp i.property)
  choose R rg rf hp f hf using ex
  have ht : IsPGroup p (∀ i, R i) := by
    intro x
    choose n hn using fun i => hp i (x i)
    refine ⟨Finset.univ.sup n,?_⟩
    funext i
    change x i ^ p ^ Finset.univ.sup n = 1
    have hu : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ _)
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hu
    rw [hm,pow_add,pow_mul,hn,one_pow]
  refine ⟨_,inferInstance,inferInstance,ht,MonoidHom.pi f,?_⟩
  intro x hx y hy he
  by_contra hn
  let i : I := ⟨(⟨x,hx⟩,⟨y,hy⟩),hn⟩
  have hh : f i x = f i y := congrFun he i
  exact hf i (by change f i (x*y⁻¹) = 1;rw [map_mul,map_inv,hh,mul_inv_cancel])

theorem detect_group_ring (hr : ResiduallyP G p) {a : GroupRing G p} (ha : a ≠ 0) :
    ∃ (R : Type u) (_ : Group R) (_ : Finite R), IsPGroup p R ∧
      ∃ f : G →* R, push p f a ≠ 0 := by
  obtain ⟨R,hg,hf,hp,q,hq⟩ := detect_finset hr a.coeff.support
  refine ⟨R,hg,hf,hp,q,fun h => ha ?_⟩
  exact push_injOn hq (Finset.Subset.refl _) (by simp) (h.trans (map_zero _).symm)

end Parafree.Fractions
