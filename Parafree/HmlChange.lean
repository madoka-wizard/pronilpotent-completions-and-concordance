module

public import Parafree.HmlSurface
import Lean.Elab.Tactic.Omega

/-!
# Change of trivial coefficients on integral cycles
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Coeff

open groupHomology Finsupp

section Lift

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

def overZ [mx : Module ℤ X] [my : Module ℤ Y] (f : X →+ Y) : X →ₗ[ℤ] Y where
  toFun := f
  map_add' := map_add f
  map_smul' n x := by
    cases Subsingleton.elim (AddCommGroup.toIntModule X) mx
    cases Subsingleton.elim (AddCommGroup.toIntModule Y) my
    exact map_zsmul f n x

variable (f : X →+ Y) (hf : Function.Surjective f) (g : X →+ Z)
  (hg : ∀ x, f x = 0 → g x = 0)

def descend : Y →+ Z :=
  f.liftOfSurjective hf ⟨g,fun {x} hx => hg x hx⟩

theorem descend_apply (x : X) : descend f hf g hg (f x) = g x :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

end Lift

variable {ι G V : Type} [Group G] [AddCommGroup V]

def chain (v : V) : (ι →₀ ℤ) →+ (ι →₀ V) :=
  (linearCombination ℤ (fun i => single i v)).toAddMonoidHom

theorem chain_single (v : V) (i : ι) (n : ℤ) :
    chain v (single i n) = single i (n • v) := by
  change linearCombination ℤ (fun j => single j v) (single i n) = _
  rw [linearCombination_single,smul_single]

theorem chain_one (v : V) (i : ι) : chain v (single i 1) = single i v := by
  rw [chain_single,one_smul]

theorem chain_add (v w : V) (x : ι →₀ ℤ) : chain (v+w) x = chain v x + chain w x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]; abel
  | single i n => rw [chain_single,chain_single,chain_single,smul_add,single_add]

variable (R : Type) [CommRing R] [Module R V]

abbrev T (R G V : Type) [CommRing R] [Group G] [AddCommGroup V] [Module R V] :=
  Rep.trivial R G V

theorem chain_d₂ (v : V) (x : G × G →₀ ℤ) :
    d₂₁ (T R G V) (chain v x) = chain v (d₂₁ (T ℤ G ℤ) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single i n =>
    rw [chain_single,d₂₁_single,d₂₁_single,map_add,map_sub,chain_single,chain_single,chain_single]
    rfl

theorem chain_d₃ (v : V) (x : G × G × G →₀ ℤ) :
    d₃₂ (T R G V) (chain v x) = chain v (d₃₂ (T ℤ G ℤ) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single i n =>
    rw [chain_single,d₃₂_single,d₃₂_single,map_sub,map_add,map_sub,chain_single,chain_single,
      chain_single,chain_single]
    rfl

def cycles (v : V) : cycles₂ (T ℤ G ℤ) →+ cycles₂ (T R G V) :=
  AddMonoidHom.mk' (fun x => ⟨chain v x.val,by
    change d₂₁ (T R G V) (chain v x.val) = 0
    rw [chain_d₂,show d₂₁ (T ℤ G ℤ) x.val = 0 from x.property,map_zero]⟩)
    (fun x y => Subtype.ext (map_add (chain v) _ _))

variable {R}

def pi₂ (A : Rep R G) : cycles₂ A →+ H2 A := (H2π A).hom.toAddMonoidHom

theorem pi₂_surj (A : Rep R G) : Function.Surjective (pi₂ A) :=
  (ModuleCat.epi_iff_surjective (H2π A)).mp inferInstance

theorem pi₂_kernel {A : Rep R G} (x : cycles₂ A) :
    pi₂ A x = 0 ↔ x.val ∈ boundaries₂ A := H2π_eq_zero_iff x

variable (R)

theorem respects (v : V) (x : cycles₂ (T ℤ G ℤ)) (hx : pi₂ _ x = 0) :
    (pi₂ (T R G V)).comp (cycles R v) x = 0 := by
  apply (pi₂_kernel _).mpr
  obtain ⟨w,hw⟩ := (pi₂_kernel x).mp hx
  refine ⟨chain v w,?_⟩
  exact (chain_d₃ R v w).trans (congrArg (chain v) hw)

def change (G : Type) [Group G] (v : V) : Surface.second ℤ G →+ H2 (T R G V) :=
  descend _ (pi₂_surj (T ℤ G ℤ)) _ (respects R v)

theorem change_pi₂ (v : V) (x : cycles₂ (T ℤ G ℤ)) :
    change R G v (pi₂ _ x) = pi₂ _ (cycles R v x) :=
  descend_apply _ _ _ _ _

theorem change_add (v w : V) (x : Surface.second ℤ G) :
    change R G (v+w) x = change R G v x + change R G w x := by
  obtain ⟨y,rfl⟩ := pi₂_surj (T ℤ G ℤ) x
  rw [change_pi₂,change_pi₂,change_pi₂,← map_add]
  exact congrArg (pi₂ _) (Subtype.ext (chain_add v w y.val))

end Parafree.Pro.Homology.Coeff
