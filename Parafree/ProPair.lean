module

public import Parafree.ProImage
public import Parafree.RegularPair
import Lean.Elab.Tactic.Omega

/-!
# Separating pairs by simultaneous lifts of the two continuous characters
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z

variable {α G J : Type u} [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

open Fractions

variable {e : G →* P α} {Q : Type u} [Group Q]

def DistinguishesAt (p : ℕ) (e : G →* P α) (x y : G) : Prop :=
  ∃ χ : G →* Cp p, Small p e χ ∧ χ x = 1 ∧ χ y ≠ 1

theorem pair_at (hi : Function.Injective e) (hp : p.Prime) {x y : G} (hn : ¬ Commute x y) :
    ∃ (B : Subgroup G) (hx : x ∈ B) (hy : y ∈ B), OpenAt p e B ∧
      DistinguishesAt p (e.comp B.subtype) (⟨x,hx⟩ : B) ⟨y,hy⟩ ∧
      DistinguishesAt p (e.comp B.subtype) (⟨y,hy⟩ : B) ⟨x,hx⟩ := by
  have hne : x*y*(y*x)⁻¹ ≠ 1 := fun e => hn (mul_inv_eq_one.mp e)
  obtain ⟨Q,hQ,hf,hq,f,hsf,he⟩ := small_residual hi hp hne
  rw [map_mul,map_inv,map_mul,map_mul,ne_eq,mul_inv_eq_one] at he
  let C := Subgroup.closure ({f x,f y} : Set Q)
  have hx : f x ∈ C := Subgroup.subset_closure (by simp)
  have hy : f y ∈ C := Subgroup.subset_closure (by simp)
  let a : C := ⟨_,hx⟩
  let b : C := ⟨_,hy⟩
  have hnc : ¬ Commute a b := fun e => he (congrArg Subtype.val e)
  have hs : Subgroup.closure ({a,b} : Set C) = ⊤ := closure_pair rfl _ _
  obtain ⟨χ,hχ,hχ'⟩ := finite_pair_char hp (hq.to_subgroup C) hnc hs
  obtain ⟨ψ,hψ,hψ'⟩ := finite_pair_char hp (hq.to_subgroup C)
    (x := b) (y := a) (fun e => hnc e.symm) (by rwa [Set.pair_comm])
  let B := C.comap f
  let q : B →* C := (f.comp B.subtype).codRestrict C (fun g => g.property)
  have ht : Small p (e.comp B.subtype) q := (hsf.pre B.subtype).restrict _
  exact ⟨B,hx,hy,hsf.openAt.mono (MonoidHom.ker_le_comap _ _),
    ⟨χ.comp q,ht.comp χ,hχ,hχ'⟩,⟨ψ.comp q,ht.comp ψ,hψ,hψ'⟩⟩

open MonoidAlgebra MulAction

theorem lift_cross_at [Fintype Q] (hp : p.Prime) (hq : IsPGroup p Q)
    (q : G →* Q) (χ : G →* Cp p)
    (hs : Small p e q) (hχ : Small p e χ) :
    ∃ d : G → GroupRing Q p, Cross ((regular Q p).comp q) d ∧
      ∀ g, total Q p (d g) = (χ g).toAdd := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hc : IsPGroup p (Cp p) :=
    IsPGroup.of_card (n := 1) (by rw [pow_one]
                                  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p))
  have hd := Wreath.isPGroup hc hq
  obtain ⟨s,_,hl⟩ := (hχ.prod hs).lift hp hd (totalHom Q p) (total_onto Q p)
  have he (g : G) : (s g).right = q g :=
    congrArg Prod.snd (DFunLike.congr_fun hl g)
  refine ⟨fun x => baseVec Q p (s x),?_,fun g =>
    congrArg (fun z : Cp p × Q => z.1.toAdd) (DFunLike.congr_fun hl g)⟩
  intro x y
  dsimp only
  rw [map_mul,base_mul,he]
  rfl

theorem no_pair_at [Fintype Q] (hp : p.Prime) (hq : IsPGroup p Q)
    {x y : G} (h₁ : DistinguishesAt p e x y) (h₂ : DistinguishesAt p e y x)
    (q : G →* Q) (hs : Small p e q) {a b : GroupRing Q p}
    (hr : ∀ d : G → GroupRing Q p, Cross ((regular Q p).comp q) d →
      a*d x + b*d y = 0) : a = 0 ∧ b = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Finite (GroupRing Q p) := finite_regular hp
  let A := relations p q x y
  by_contra hn
  have hn' : (⟨(a,b),hr⟩ : A) ≠ 0 := fun e => hn
    ⟨congrArg (fun v : A => v.val.1) e,congrArg (fun v : A => v.val.2) e⟩
  have ht : Nontrivial A := ⟨_,_,hn'⟩
  have hz : (0 : A) ∈ fixedPoints Q A := by
    intro t
    exact Subtype.ext (Prod.ext (mul_zero _) (mul_zero _))
  obtain ⟨v,hv,hne⟩ := hq.exists_fixed_point_of_prime_dvd_card_of_fixed_point A
    (p_dvd_card A hp) hz
  have hv₁ (t : Q) : regular Q p t * v.val.1 = v.val.1 :=
    congrArg (fun v : A => v.val.1) (hv t)
  have hv₂ (t : Q) : regular Q p t * v.val.2 = v.val.2 :=
    congrArg (fun v : A => v.val.2) (hv t)
  have hu (χ : G →* Cp p) (hc : Small p e χ) :
      (χ x).toAdd • v.val.1 + (χ y).toAdd • v.val.2 = 0 := by
    obtain ⟨d,hd,he⟩ := lift_cross_at hp hq q χ hs hc
    have hh := v.property d hd
    rwa [invariant_mul hv₁,invariant_mul hv₂,he,he] at hh
  obtain ⟨χ,hc,hχ,hχ'⟩ := h₁
  obtain ⟨ψ,hp',hψ,hψ'⟩ := h₂
  have hy : (χ y).toAdd ≠ 0 := fun e => hχ' (Multiplicative.toAdd.injective e)
  have hx : (ψ x).toAdd ≠ 0 := fun e => hψ' (Multiplicative.toAdd.injective e)
  have u := hu χ hc
  have w := hu ψ hp'
  rw [hχ,toAdd_one,zero_smul,zero_add] at u
  rw [hψ,toAdd_one,zero_smul,add_zero] at w
  exact hne (Subtype.ext (Prod.ext ((smul_eq_zero.mp w).resolve_left hx).symm
    ((smul_eq_zero.mp u).resolve_left hy).symm))

end Parafree.Pro
