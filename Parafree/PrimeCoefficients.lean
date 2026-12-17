module

public import Parafree.IntegralTerms
public import Parafree.Layer
import Lean.Elab.Tactic.Omega

/-!
# The integral coefficient ring and inversion of scalar monomials
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

namespace Model

open MonoidAlgebra

variable (M : Model G p) (hp : p.Prime) (H : Subgroup G)

theorem act_on {g : G} (hg : g ∈ H) : M.act g ∈ (M.on H).range :=
  ⟨_,M.on_reg H ⟨g,hg⟩⟩

include hp in
theorem on_iff {a : M.D} : a ∈ (M.on H).range ↔ Terms M.act H a := by
  constructor
  · have : NeZero p := ⟨hp.ne_zero⟩
    rintro ⟨x,rfl⟩
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact .zero
    | add _ _ h₁ h₂ => rw [map_add]; exact .add h₁ h₂
    | single g a =>
      have he : single g a = (a.val : GroupRing H p) * regular H p g := by
        rw [MonoidAlgebra.natCast_def,of_apply,single_mul_single,ZMod.natCast_zmod_val,
          one_mul,mul_one]
      rw [he,map_mul,map_natCast,on_reg]
      exact .term a.val g.property
  exact fun h => h.into fun _ hg => M.act_on H hg

noncomputable def base [H.Normal] : Coeff M.act H where
  ring := (M.on H).range
  group := M.act_on H
  stable := by
    intro g x hx
    apply (M.on_iff hp H).mpr
    apply (((M.on_iff hp H).mp hx).conjugate g).mono
    rintro _ ⟨t,ht,rfl⟩
    exact Subgroup.Normal.conj_mem inferInstance t ht g
  le := by
    rintro _ ⟨x,rfl⟩
    exact M.on_mem_hull H hp x

include hp in
theorem inv_nat (n : ℕ) : (n : M.D)⁻¹ ∈ (M.on H).range := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := M.ρ.comp (algebraMap (ZMod p) (GroupRing G p))
  have he : (n : M.D)⁻¹ = f ((n : ZMod p)⁻¹) := by rw [map_inv₀,map_natCast]
  rw [he]
  have hu (z : ZMod p) : f z ∈ (M.on H).range := by
    have hh := map_natCast f z.val
    rw [ZMod.natCast_zmod_val] at hh
    rw [hh]
    exact natCast_mem _ _
  exact hu _

include hp in
theorem inv_monomial (n : ℕ) {g : G} (hg : g ∈ H) :
    ((n : M.D) * M.act g)⁻¹ ∈ (M.on H).range := by
  rw [mul_inv_rev,← act_inv]
  exact mul_mem (M.act_on H (H.inv_mem hg)) (M.inv_nat hp H _)

end Model

end Parafree.Fractions
