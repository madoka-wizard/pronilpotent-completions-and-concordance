module

public import Parafree.HmlChange
public import Parafree.HmlBarSplit
import Lean.Elab.Tactic.Omega

/-!
# The natural tensor map and a left inverse on homology
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Coeff

open groupHomology Finsupp
open scoped TensorProduct

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

def bilinear [Module ℤ X] [Module ℤ Y] [Module ℤ Z] (f : X → Y → Z)
    (hx : ∀ a b y, f (a+b) y = f a y + f b y)
    (hy : ∀ x a b, f x (a+b) = f x a + f x b) : X →ₗ[ℤ] Y →ₗ[ℤ] Z :=
  overZ (AddMonoidHom.mk' (fun x => overZ (AddMonoidHom.mk' (f x) (hy x))) fun a b =>
    LinearMap.ext (hx a b))

variable (R G V : Type) [CommRing R] [Group G] [AddCommGroup V] [Module R V]

def natural : Surface.second ℤ G ⊗[ℤ] V →+ H2 (T R G V) :=
  (TensorProduct.lift (bilinear (fun a (v : V) => change R G v a)
    (fun a b v => map_add (change R G v) a b) (fun a v w => change_add R v w a))).toAddMonoidHom

theorem natural_tmul (a : Surface.second ℤ G) (v : V) :
    natural R G V (a ⊗ₜ[ℤ] v) = change R G v a :=
  rfl

variable {R G V}

/-- A splitting is needed only for the proof of bijectivity. -/
structure Split (G : Type) [Group G] where
  t : (G →₀ ℤ) →ₗ[ℤ] (G × G →₀ ℤ)
  section_law : ∀ x, bd G (t (bd G x)) = bd G x

namespace Split

variable (s : Split G)

def project : (G × G →₀ ℤ) →+ cycles₂ (T ℤ G ℤ) :=
  AddMonoidHom.mk' (fun x => ⟨x - s.t (bd G x),by
    change bd G (x - s.t (bd G x)) = 0
    rw [map_sub,s.section_law,sub_self]⟩) (by
      intro x y
      apply Subtype.ext
      change x + y - s.t (bd G (x+y)) = (x - s.t (bd G x)) + (y - s.t (bd G y))
      rw [map_add,map_add]
      abel)

theorem project_cycle (x : cycles₂ (T ℤ G ℤ)) : s.project x.val = x := by
  apply Subtype.ext
  change x.val - s.t (bd G x.val) = x.val
  rw [show bd G x.val = 0 from x.property,map_zero,sub_zero]

def extended : (G × G →₀ ℤ) →+ Surface.second ℤ G := (pi₂ _).comp s.project

def extract (V : Type) [AddCommGroup V] :
    (G × G →₀ V) →+ (Surface.second ℤ G ⊗[ℤ] V) :=
  liftAddHom fun i => (TensorProduct.mk ℤ _ V (s.extended (single i 1))).toAddMonoidHom

theorem extract_single (i : G × G) (v : V) :
    s.extract V (single i v) = s.extended (single i 1) ⊗ₜ[ℤ] v :=
  liftAddHom_apply_single _ _ _

theorem extract_change (v : V) (x : G × G →₀ ℤ) :
    s.extract V (chain v x) = s.extended x ⊗ₜ[ℤ] v := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,TensorProduct.add_tmul]
  | single i n =>
    have hn : single i n = n • single i (1 : ℤ) := by simp [smul_single]
    let f : Surface.second ℤ G →+ (Surface.second ℤ G ⊗[ℤ] V) :=
      AddMonoidHom.mk' (fun a => a ⊗ₜ[ℤ] v) fun a b => TensorProduct.add_tmul a b v
    rw [hn,map_zsmul,map_zsmul,chain_one,s.extract_single]
    exact (map_zsmul (f.comp s.extended) n (single i (1 : ℤ))).symm

theorem extracted_boundary (x : G × G × G →₀ ℤ) :
    s.extended (d₃₂ (T ℤ G ℤ) x) = 0 := by
  let z : cycles₂ (T ℤ G ℤ) :=
    ⟨_,boundaries₂_le_cycles₂ _ (show d₃₂ (T ℤ G ℤ) x ∈ boundaries₂ _ from ⟨x,rfl⟩)⟩
  change pi₂ _ (s.project z.val) = 0
  rw [s.project_cycle]
  exact (pi₂_kernel z).mpr ⟨x,rfl⟩

variable (R)

theorem extract_boundary (x : G × G × G →₀ V) :
    s.extract V (d₃₂ (T R G V) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  | single i v =>
    rw [← chain_one v i,chain_d₃,s.extract_change,s.extracted_boundary,TensorProduct.zero_tmul]

def inverse (V : Type) [AddCommGroup V] [Module R V] :
    H2 (T R G V) →+ (Surface.second ℤ G ⊗[ℤ] V) :=
  descend _ (pi₂_surj (T R G V))
    ((s.extract V).comp (cycles₂ (T R G V)).subtype.toAddMonoidHom) (by
      intro x hx
      obtain ⟨w,hw⟩ := (pi₂_kernel x).mp hx
      exact (congrArg (s.extract V) hw.symm).trans (s.extract_boundary R w))

theorem inverse_pi₂ (x : cycles₂ (T R G V)) :
    s.inverse R V (pi₂ _ x) = s.extract V x.val :=
  descend_apply _ _ _ _ _

theorem left (x : Surface.second ℤ G ⊗[ℤ] V) :
    s.inverse R V (natural R G V x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul a v =>
    obtain ⟨y,rfl⟩ := pi₂_surj (T ℤ G ℤ) a
    rw [natural_tmul R G V,change_pi₂ R v y,s.inverse_pi₂ R (cycles R v y)]
    change s.extract V (chain v y.val) = _
    rw [s.extract_change,extended,AddMonoidHom.comp_apply,s.project_cycle]

end Split

end Parafree.Pro.Homology.Coeff
