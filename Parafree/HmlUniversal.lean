module

public import Parafree.HmlTensor
import Lean.Elab.Tactic.Omega

/-!
# Universal coefficients for trivial actions with free integral abelianization
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Coeff

open groupHomology Finsupp
open scoped TensorProduct

variable {G : Type} [Group G] (R : Type) [CommRing R] {V : Type} [AddCommGroup V] [Module R V]

namespace Split

variable (s : Split G)

def liftT (V : Type) [AddCommGroup V] : (G →₀ V) →+ (G × G →₀ V) :=
  liftAddHom fun i => AddMonoidHom.mk' (fun v => chain v (s.t (single i 1)))
    (fun v w => chain_add v w _)

theorem liftT_single (i : G) (v : V) :
    s.liftT V (single i v) = chain v (s.t (single i 1)) :=
  liftAddHom_apply_single _ _ _

def liftP (V : Type) [AddCommGroup V] [Module R V] : (G × G →₀ V) →+ cycles₂ (T R G V) :=
  liftAddHom fun i => AddMonoidHom.mk' (fun v => cycles R v (s.project (single i 1)))
    (fun v w => Subtype.ext (chain_add v w _))

theorem liftP_single (i : G × G) (v : V) :
    s.liftP R V (single i v) = cycles R v (s.project (single i 1)) :=
  liftAddHom_apply_single _ _ _

theorem liftP_val (x : G × G →₀ V) :
    (s.liftP R V x).val = x - s.liftT V (d₂₁ (T R G V) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,Submodule.coe_add,hx,hy]
    abel
  | single i v =>
    rw [s.liftP_single R i v]
    change chain v (single i 1 - s.t (d₂₁ (T ℤ G ℤ) (single i 1))) = _
    rw [map_sub,chain_one,d₂₁_single,d₂₁_single]
    change single i v - chain v (s.t (single i.2 1 - single (i.1*i.2) 1 + single i.1 1)) =
      single i v - s.liftT V (single i.2 v - single (i.1*i.2) v + single i.1 v)
    simp only [map_add,map_sub,s.liftT_single]

theorem natural_extract (x : G × G →₀ V) :
    natural R G V (s.extract V x) = pi₂ _ (s.liftP R V x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single i v =>
    rw [s.extract_single,natural_tmul,s.liftP_single R i v]
    exact change_pi₂ R v (s.project (single i 1))

theorem right (x : H2 (T R G V)) : natural R G V (s.inverse R V x) = x := by
  obtain ⟨y,rfl⟩ := pi₂_surj (T R G V) x
  rw [s.inverse_pi₂ R y,s.natural_extract R]
  apply congrArg (pi₂ _)
  apply Subtype.ext
  rw [s.liftP_val R y.val,show d₂₁ (T R G V) y.val = 0 from y.property,map_zero,sub_zero]

end Split

variable (G V : Type) [Group G] [AddCommGroup V] [Module R V]

theorem bijective [Module.Free ℤ (Ab G)] : Function.Bijective (natural R G V) := by
  obtain ⟨t,h⟩ := partial_inverse G
  let s : Split G := ⟨t,h⟩
  exact ⟨Function.LeftInverse.injective (s.left R),Function.RightInverse.surjective (s.right R)⟩

/-- The forward map is induced by sending the integral coefficient 1 to v. -/
def universal [Module.Free ℤ (Ab G)] : (Surface.second ℤ G ⊗[ℤ] V) ≃+ H2 (T R G V) :=
  AddEquiv.ofBijective _ (bijective R G V)

def completion (α : Type) [Finite α] :
    (Surface.second ℤ (P α) ⊗[ℤ] V) ≃+ H2 (T R (P α) V) := by
  let _ := ab_free α
  exact universal R (P α) V

end Parafree.Pro.Homology.Coeff
