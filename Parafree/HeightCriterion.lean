module

public import Parafree.HeightRange
public import Parafree.Torus
import Lean.Elab.Tactic.Omega

/-!
# Restriction to subgroups and the orbit condition on a free kernel
-/

@[expose] public section

namespace Parafree.Height

universe u v

open Fractions

variable {G : Type u} [Group G] {Q : Type u} [Group Q] {p r : ℕ}
    {χ : G →* Multiplicative ℤ} {b t x y : G}
    {M : Type v} [Group M] {ι : M →* G}

theorem Restricted.of_injective (h : Restricted χ) {L : Type u} [Group L]
    (e : L →* G) (he : Function.Injective e)
    {ψ : L →* Multiplicative ℤ} (s : Splitting ψ) (hk : ψ.ker = (χ.comp e).ker) :
    Restricted ψ := by
  intro b hb hb' M _ _ ι hi
  have heq {x y : L} : ψ x = ψ y ↔ χ (e x) = χ (e y) := by
    rw [← mul_inv_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker,hk,
      MonoidHom.mem_ker,MonoidHom.comp_apply,map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one]
  have h₁ : ∀ i, χ ((e.comp ι) i) = 1 :=
    fun i => (heq.mp ((hi i).trans (map_one ψ).symm)).trans (by rw [map_one,map_one])
  have h₂ : χ (e b) = 1 := (heq.mp (hb'.trans (map_one ψ).symm)).trans (by rw [map_one,map_one])
  have hf := h (e b) (fun he' => hb (he (he'.trans (map_one e).symm))) h₂ M (e.comp ι) h₁
  choose v hv using s.surjective
  let f (z : Multiplicative ℤ) := χ (e (v z))
  have hj : Function.Injective f := by
    intro x y he'
    exact (hv x).symm.trans ((heq.mpr he').trans (hv y))
  have hsub : f '' values ψ b ι ⊆ values χ (e b) (e.comp ι) := by
    rintro _ ⟨_,⟨g,rfl,x,hx⟩,rfl⟩
    refine ⟨e g,heq.mp (hv _).symm,x,?_⟩
    rw [MonoidHom.comp_apply,hx,map_mul,map_mul,map_inv]
  exact Set.Finite.of_finite_image (hf.subset hsub) hj.injOn

def Escapes (α : G ≃* G) : Prop :=
  ∀ (U : Subgroup G), U.FG → ∀ b : G, b ≠ 1 →
    Set.Finite {n : ℕ | ∃ g : G, g * (α ^ n) b * g⁻¹ ∈ U}

theorem Restricted.escapes (h : Restricted χ) (s : Splitting χ) :
    Escapes (MulAut.conjNormal s.t : χ.ker ≃* χ.ker) := by
  intro U hu b hb
  let _ := (Group.fg_iff_subgroup_fg _).mpr hu
  let ι := χ.ker.subtype.comp U.subtype
  have hi : ∀ i, χ (ι i) = 1 := fun i => MonoidHom.mem_ker.mp i.val.property
  have hf := h b.val (fun he => hb (Subtype.ext he)) (MonoidHom.mem_ker.mp b.property) U ι hi
  let f (n : ℕ) := Multiplicative.ofAdd (n:ℤ)
  have he : Function.Injective f := by
    intro m n hm
    exact Int.ofNat_injective (congrArg Multiplicative.toAdd hm)
  apply Set.Finite.of_finite_image _ he.injOn
  apply hf.subset
  rintro _ ⟨n,⟨g,hg⟩,rfl⟩
  refine ⟨g.val * s.t^n,?_,⟨_,hg⟩,?_⟩
  · apply Multiplicative.toAdd.injective
    rw [map_mul,MonoidHom.mem_ker.mp g.property,one_mul,s.height_power]
    rfl
  change (g * (MulAut.conjNormal s.t ^ n) b * g⁻¹ : χ.ker).val = _
  rw [← map_pow,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,MulAut.conjNormal_apply,
    mul_inv_rev g.val]
  simp only [mul_assoc]

end Parafree.Height
