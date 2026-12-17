module

public import Parafree.AugmentLift
import Lean.Elab.Tactic.Omega

/-!
# Independence of two universal derivative rows over every finite p-quotient
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {Q : Type u} [Group Q] {p : ℕ}

open MonoidAlgebra


open MulAction

theorem finite_regular [Finite Q] (hp : p.Prime) : Finite (GroupRing Q p) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  exact Finite.of_injective (fun a : GroupRing Q p => (a.coeff : Q → ZMod p))
    (fun _ _ h => MonoidAlgebra.ext (Finsupp.ext (congrFun h)))

theorem invariant_coeff {a : GroupRing Q p} (h : ∀ t, regular Q p t * a = a) (x : Q) :
    a.coeff x = a.coeff 1 := by
  have he := congrArg (fun y : GroupRing Q p => y.coeff x) (h x)
  simpa [regular,coeff_single_mul_apply] using he.symm

theorem invariant_mul [Fintype Q] {a : GroupRing Q p} (h : ∀ t, regular Q p t * a = a)
    (b : GroupRing Q p) : a*b = total Q p b • a := by
  classical
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp [total]
  | add b c hb hc => simp [total,Finset.sum_add_distrib,mul_add,hb,hc,add_smul]
  | single t c =>
    have ht : total Q p (single t c) = c := by simp [total,Finsupp.single_apply]
    rw [ht]
    ext x
    rw [coeff_mul_single_apply,coeff_smul,Finsupp.smul_apply,smul_eq_mul,
      invariant_coeff h (x*t⁻¹),invariant_coeff h x,mul_comm]

def relations (p : ℕ) (q : G →* Q) (g h : G) :
    Submodule (ZMod p) (GroupRing Q p × GroupRing Q p) where
  carrier := {x | ∀ d : G → GroupRing Q p, Cross ((regular Q p).comp q) d →
    x.1 * d g + x.2 * d h = 0}
  zero_mem' := fun _ _ => by simp
  add_mem' := by
    intro x y hx hy d hd
    simp only [Prod.fst_add,Prod.snd_add,add_mul]
    rw [add_add_add_comm,hx _ hd,hy _ hd,add_zero]
  smul_mem' := by
    intro k x hx d hd
    simp only [Prod.smul_fst,Prod.smul_snd,smul_mul_assoc]
    rw [← smul_add,hx _ hd,smul_zero]

noncomputable instance rel_action (p : ℕ) (q : G →* Q) (g h : G) :
    MulAction Q (relations p q g h) where
  smul t x := ⟨(regular Q p t * x.val.1,regular Q p t * x.val.2),fun d hd => by
    change regular Q p t * x.val.1 * d g + regular Q p t * x.val.2 * d h = 0
    rw [mul_assoc,mul_assoc,← mul_add,x.property d hd,mul_zero]⟩
  one_smul x := by
    apply Subtype.ext
    change (regular Q p 1 * x.val.1,regular Q p 1 * x.val.2) = x.val
    rw [map_one,one_mul,one_mul]
  mul_smul t u x := by
    apply Subtype.ext
    change (regular Q p (t*u) * x.val.1,regular Q p (t*u) * x.val.2) =
      (regular Q p t * (regular Q p u * x.val.1),regular Q p t * (regular Q p u * x.val.2))
    rw [map_mul,mul_assoc,mul_assoc]

theorem p_dvd_card (V : Type v) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [Nontrivial V] (hp : p.Prime) : p ∣ Nat.card V := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ht : IsPGroup p (Multiplicative V) := by
    intro x
    refine ⟨1,?_⟩
    apply Multiplicative.toAdd.injective
    rw [pow_one,toAdd_pow,← Nat.cast_smul_eq_nsmul (ZMod p),
      ZMod.natCast_self,zero_smul]
    rfl
  have hlt : 1 < Nat.card (Multiplicative V) := Finite.one_lt_card
  exact (Nat.card_congr Multiplicative.toAdd) ▸
    ht.card_eq_or_dvd.resolve_left (ne_of_gt hlt)

theorem no_pair_relation [Fintype Q] (hp : p.Prime) (hq : IsPGroup p Q)
    (h : Lifts G p) {x y : G} (h₁ : Distinguishes p x y) (h₂ : Distinguishes p y x)
    (q : G →* Q) {a b : GroupRing Q p}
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
  have hu (χ : G →* Cp p) :
      (χ x).toAdd • v.val.1 + (χ y).toAdd • v.val.2 = 0 := by
    obtain ⟨d,hd,he⟩ := lift_cross h hp hq q χ
    have hh := v.property d hd
    rwa [invariant_mul hv₁,invariant_mul hv₂,he,he] at hh
  obtain ⟨χ,hχ,hχ'⟩ := h₁
  obtain ⟨ψ,hψ,hψ'⟩ := h₂
  have hy : (χ y).toAdd ≠ 0 := fun e => hχ' (Multiplicative.toAdd.injective e)
  have hx : (ψ x).toAdd ≠ 0 := fun e => hψ' (Multiplicative.toAdd.injective e)
  have u := hu χ
  have w := hu ψ
  rw [hχ,toAdd_one,zero_smul,zero_add] at u
  rw [hψ,toAdd_one,zero_smul,add_zero] at w
  exact hne (Subtype.ext (Prod.ext ((smul_eq_zero.mp w).resolve_left hx).symm
    ((smul_eq_zero.mp u).resolve_left hy).symm))

end Parafree.Fractions
