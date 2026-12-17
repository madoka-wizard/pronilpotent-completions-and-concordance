module

public import Parafree.ProGauge
public import Parafree.FreeProjective
import Lean.Elab.Tactic.Omega

/-!
# Straightening an additive cocycle over an almost equality class
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z b

open Relative Almost
open scoped MonoidAlgebra

variable {K : Type u} [Group K] {V : Type v} [MulAction K V]
  {I : Type w} [MulAction K I] {Z : Type z}
  {k : Type b} [CommRing k]

variable {Y : Type*} [AddCommGroup Y] [Module k[K] Y]

def NoFixedVector (k : Type b) [CommRing k] (K : Type u) [Group K]
    (Y : Type*) [AddCommGroup Y] [Module k[K] Y] : Prop :=
  ∀ (g : K), g ≠ 1 → ∀ y : Y, unitVec k g • y = y → y = 0

def actionByUnits (k : Type b) [CommRing k] (K : Type u) [Group K]
    (Y : Type*) [AddCommGroup Y] [Module k[K] Y] : K →* MulAut (Multiplicative Y) :=
  (unitsAction k ⊤ Y).comp Subgroup.topEquiv.symm.toMonoidHom

abbrev Aff (k : Type b) [CommRing k] (K : Type u) [Group K]
    (Y : Type*) [AddCommGroup Y] [Module k[K] Y] :=
  Multiplicative Y ⋊[actionByUnits k K Y] K

abbrev direction (k : Type b) [CommRing k] (K : Type u) [Group K]
    (Y : Type*) [AddCommGroup Y] [Module k[K] Y] : Aff k K Y →* K :=
  SemidirectProduct.rightHom

def transVec (a : Aff k K Y) := a.left.toAdd

theorem trans_mul (a b : Aff k K Y) :
    transVec (a*b) = transVec a + unitVec k a.right • transVec b := rfl

theorem aff_rigid (h : NoFixedVector k K Y) : RigidKernel (direction k K Y) := by
  intro c a b hc ha hb he
  change a.right = 1 at ha
  change b.right = 1 at hb
  let z := b⁻¹*a
  have hz : z.right = 1 := by simp [z,ha,hb]
  have hcomm : z * c = c * z := by
    have hh := congrArg (fun x => b⁻¹ * x * a) he
    simpa [z,mul_assoc] using hh
  have hv := congrArg transVec hcomm
  rw [trans_mul z c,trans_mul c z,hz,unitVec_one,one_smul,add_comm (transVec c)] at hv
  have h0 := h c.right hc (transVec z) (add_right_cancel hv.symm)
  have he' : b⁻¹*a = 1 := SemidirectProduct.ext (Multiplicative.toAdd.injective h0) hz
  exact (inv_mul_eq_one.mp he').symm

theorem straighten [Finite Z] [Countable K] (W : World K V I Z)
    (hf : NoFiniteSubgroups K) (hr : ResiduallyP K 2) (hy : NoFixedVector k K Y)
    (d : K → V → Y)
    (hd : ∀ g h v, d (g*h) v = d g (h • v) + unitVec k g • d h v) :
    ∃ (a : V → Y) (r : K → Y), ∀ g v,
      a (g • v) + d g v = r g + unitVec k g • a v := by
  let π := direction k K Y
  let C : ActionLift π V :=
    { val := fun g v => ⟨Multiplicative.ofAdd (d g v),g⟩
      proj := fun _ _ => rfl
      mul := fun g h v => SemidirectProduct.ext (congrArg Multiplicative.ofAdd (hd g h v)) rfl }
  have hs : Function.Surjective π := fun g => ⟨⟨1,g⟩,rfl⟩
  obtain ⟨σ,hσ,⟨a,ha,he⟩⟩ := gauge_limit W C hf hr hs (aff_rigid hy)
  refine ⟨fun v => transVec (a v),fun g => transVec (σ g),fun g v => ?_⟩
  have hh := congrArg transVec (he g v)
  have h1 (v) : (a v).right = 1 := ha v
  have h2 : (σ g).right = g := hσ g
  rw [trans_mul,trans_mul,h1,h2,unitVec_one,one_smul] at hh
  exact hh

end Parafree.Pro
