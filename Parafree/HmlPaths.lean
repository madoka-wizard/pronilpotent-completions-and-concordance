module

public import Parafree.HmlCompare
import Lean.Elab.Tactic.Omega

/-!
# Bar chains with coefficients in the regular representation of a quotient
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cosets

open CategoryTheory groupHomology Finsupp Cover
open scoped MonoidAlgebra

variable {R G Q I V : Type} [CommRing R] [Group G] [Group Q]
  [AddCommGroup V] [Module R V]

abbrev atom (i : I) (q : Q) (r : R) : I →₀ R[Q] := single i (MonoidAlgebra.single q r)

@[elab_as_elim]
theorem induction {motive : (I →₀ R[Q]) → Prop} (x : I →₀ R[Q]) (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (point : ∀ i q r, motive (atom i q r)) : motive x := by
  induction x using Finsupp.induction_linear with
  | zero => exact zero
  | add a b ha hb => exact add a b ha hb
  | single i v =>
    induction v using MonoidAlgebra.induction_linear with
    | zero => simpa only [single_zero] using zero
    | add a b ha hb => rw [single_add]; exact add _ _ ha hb
    | single q r => exact point i q r

def derive (f : I → Q → V) : (I →₀ R[Q]) →ₗ[R] V :=
  lsum R fun i => (linearCombination R (f i)).comp
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem derive_atom (f : I → Q → V) (i : I) (q : Q) (r : R) :
    derive f (atom i q r) = r • f i q := by
  rw [derive,atom,lsum_single]
  exact linearCombination_single R r q

theorem smul_atom (r : R) (i : I) (q : Q) : r • atom i q (1 : R) = atom i q r := by
  rw [atom,smul_single,MonoidAlgebra.smul_single',mul_one]

theorem act_atom (g q : Q) (r : R) :
    (Cover.regular R Q).ρ g (MonoidAlgebra.single q r) = MonoidAlgebra.single (g*q) r :=
  Representation.ofMulAction_single g q r

abbrev space (R : Type) [CommRing R] (π : G →* Q) := Rep.res π (Cover.regular R Q)
abbrev dest (π : G →* Q) (g : G) (q : Q) := (π g)⁻¹ * q

theorem dest_mul (π : G →* Q) (g h : G) (q : Q) :
    dest π (g*h) q = dest π h (dest π g q) := by
  simp only [dest,map_mul,mul_inv_rev,mul_assoc]

theorem d₂_atom (π : G →* Q) (g h : G) (q : Q) (r : R) :
    d₂₁ (space R π) (atom (g,h) q r) =
      atom h (dest π g q) r - atom (g*h) q r + atom g q r := by
  rw [atom,d₂₁_single]
  change single h ((Cover.regular R Q).ρ (π g⁻¹) (MonoidAlgebra.single q r)) - _ + _ = _
  rw [map_inv,act_atom]

theorem d₃_atom (π : G →* Q) (g h k : G) (q : Q) (r : R) :
    d₃₂ (space R π) (atom (g,h,k) q r) =
      atom (h,k) (dest π g q) r - atom (g*h,k) q r + atom (g,h*k) q r -
        atom (g,h) q r := by
  rw [atom,d₃₂_single]
  change single (h,k) ((Cover.regular R Q).ρ (π g⁻¹) (MonoidAlgebra.single q r)) - _ + _ - _ = _
  rw [map_inv,act_atom]

variable {H : Type} [Group H] {M : Rep.{0} R G} {N : Rep.{0} R H}

theorem map_chain₂ (f : G →* H) (u : M ⟶ Rep.res f N) (g h : G) (m : M) :
    chainsMap₂ (B := N) f u (single (g,h) m) = single (f g,f h) (u.hom m) := by
  simp [chainsMap₂]

theorem map_pi₂ (f : G →* H) (u : M ⟶ Rep.res f N) (x : cycles₂ M) :
    groupHomology.map (B := N) f u 2 (H2π M x) = H2π N (mapCycles₂ (B := N) f u x) := by
  rw [← ModuleCat.comp_apply,H2π_comp_map,ModuleCat.comp_apply]

end Parafree.Pro.Homology.Cosets
