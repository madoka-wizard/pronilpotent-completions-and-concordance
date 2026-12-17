module

public import Parafree.ProInvariance
public import Parafree.HmlShiftFunctional
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Twisted differences of invariant maps along the integer quotient
-/

noncomputable section

namespace Parafree.Pro.Cyclic

universe u v w z b

open Relative Finsupp
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {χ : G →* Multiplicative ℤ} {H : Subgroup G}
  {k : Type b} [CommRing k]
  {X : Type v} [AddCommGroup X] [Module k X] [Module k[G] X] [IsScalarTower k k[G] X]
  {Y : Type w} [AddCommGroup Y] [Module k Y] [Module k[G] Y] [IsScalarTower k k[G] Y]
  {Z : Type z} [AddCommGroup Z] [Module k Z] [Module k[G] Z] [IsScalarTower k k[G] Z]

theorem stable [H.Normal] (t : G) {f : X →ₗ[k] Y} (hf : invariant H.subtype f) :
    invariant H.subtype (conjugate t f) := by
  intro g
  let a : H := ⟨t⁻¹ * g.val * t,by
    simpa only [inv_inv] using
      (Subgroup.Normal.conj_mem (inferInstance : H.Normal) _ g.property t⁻¹)⟩
  have he : H.subtype g * t = t * H.subtype a := by
    change g.val*t = t*(t⁻¹*g.val*t)
    rw [mul_assoc, mul_inv_cancel_left]
  rw [← conjugate_mul,he,conjugate_mul,hf a]

theorem recur [H.Normal] (t : G) (f : X →ₗ[k] Y) (hf : invariant H.subtype f) :
    ∃ B : ℤ → X →ₗ[k] Y, (∀ n, invariant H.subtype (B n)) ∧
      ∀ n, B (1+n) = conjugate t (B n) - f := by
  let V := {b : X →ₗ[k] Y // invariant H.subtype b}
  let T : Equiv.Perm V :=
    { toFun := fun b => ⟨conjugate t b.val - f,fun g => by
        rw [conjugate_sub,stable t b.property g,hf g]⟩
      invFun := fun b => ⟨conjugate t⁻¹ (b.val + f),stable t⁻¹
        (show invariant H.subtype (b.val+f) from fun g => by
          rw [conjugate_add,b.property g,hf g])⟩
      left_inv := by
        intro b
        apply Subtype.ext
        change conjugate t⁻¹ (conjugate t b.val - f + f) = b.val
        rw [sub_add_cancel,← conjugate_mul,inv_mul_cancel,conjugate_one]
      right_inv := by
        intro b
        apply Subtype.ext
        change conjugate t (conjugate t⁻¹ (b.val+f)) - f = b.val
        rw [← conjugate_mul,mul_inv_cancel,conjugate_one,add_sub_cancel_right] }
  let o : V := ⟨0,fun _ => conjugate_zero _⟩
  exact ⟨fun n => ((T^n) o).val,fun n => ((T^n) o).property,fun n => by
    dsimp only
    rw [zpow_add,zpow_one,Equiv.Perm.mul_apply];rfl⟩

theorem on_generators {ι : Type*} {a b : (ι →₀ k[G]) →ₗ[k] Y}
    (h : ∀ i g, a (single i (unitVec k g)) = b (single i (unitVec k g))) : a = b := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single i r =>
    refine ring_induction k (fun r => a (single i r) = b (single i r)) (h i) ?_ ?_ r
    · intro r s hr hs
      rw [Finsupp.single_add,map_add,map_add,hr,hs]
    intro c r hr
    rw [← Finsupp.smul_single,map_smul,map_smul,hr]

end Parafree.Pro.Cyclic

end

/-!
## Inhomogeneous shift equations on projective group modules
-/

noncomputable section

namespace Parafree.Pro.Cyclic

universe u v w z b

open Relative Finsupp
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {χ : G →* Multiplicative ℤ} {H : Subgroup G}
  {k : Type b} [CommRing k]
  {X : Type v} [AddCommGroup X] [Module k X] [Module k[G] X] [IsScalarTower k k[G] X]
  {Y : Type w} [AddCommGroup Y] [Module k Y] [Module k[G] Y] [IsScalarTower k k[G] Y]
  {Z : Type z} [AddCommGroup Z] [Module k Z] [Module k[G] Z] [IsScalarTower k k[G] Z]

theorem free_solve (s : Splitting χ) {ι : Type*}
    (f : (ι →₀ k[G]) →ₗ[k] Y) (hf : invariant χ.ker.subtype f) :
    ∃ B : (ι →₀ k[G]) →ₗ[k] Y, invariant χ.ker.subtype B ∧ conjugate s.t B - B = f := by
  obtain ⟨b,hb,hs⟩ := recur s.t f hf
  let v (i : ι) (g : G) := single i (unitVec k g)
  let a (i : ι) (g : G) := b (χ g).toAdd (v i g)
  let B : (ι →₀ k[G]) →ₗ[k] Y := Finsupp.lsum k (fun i => Relative.extend k (a i))
  have he (g : G) (i : ι) : B (v i g) = b (χ g).toAdd (v i g) := by
    unfold B v
    rw [Finsupp.lsum_single,extend_unitVec]
  have act (g h : G) (i : ι) : unitVec k g • v i h = v i (g*h) := by
    unfold v
    rw [Finsupp.smul_single,smul_eq_mul,← unitVec_mul]
  have hc (g h : G) (i : ι) :
      conjugate g B (v i h) = conjugate g (b (χ (g⁻¹*h)).toAdd) (v i h) := by
    rw [conjugate_apply,conjugate_apply,act,he]
  refine ⟨B,fun x => on_generators (fun i g => ?_),on_generators (fun i g => ?_)⟩
  · change conjugate (χ.ker.subtype x) B (v i g) = B (v i g)
    rw [hc,map_mul,map_inv,show χ (χ.ker.subtype x) = 1 from x.property,
      inv_one,one_mul,hb _ x,he]
  change conjugate s.t B (v i g) - B (v i g) = f (v i g)
  have heq : (χ g).toAdd = 1 + (χ (s.t⁻¹*g)).toAdd := by
    rw [map_mul,map_inv,toAdd_mul,toAdd_inv,s.ht]
    omega
  rw [hc,he,heq,hs,LinearMap.sub_apply,sub_sub_cancel]

theorem solve (s : Splitting χ) (hx : Module.Projective k[G] X)
    (f : X →ₗ[k] Y) (hf : invariant χ.ker.subtype f) :
    ∃ B : X →ₗ[k] Y, invariant χ.ker.subtype B ∧ conjugate s.t B - B = f := by
  obtain ⟨j,hj⟩ := Module.projective_def.mp hx
  let q := Finsupp.linearCombination k[G] (id : X → X)
  let a := f.comp (q.restrictScalars k)
  have ha : invariant χ.ker.subtype a := by
    intro g
    unfold a
    rw [conjugate_comp,hf g,invariant_all]
  obtain ⟨B,hB,he⟩ := free_solve s a ha
  refine ⟨B.comp (j.restrictScalars k),fun g => ?_,?_⟩
  · rw [conjugate_comp,hB g,invariant_all]
  rw [conjugate_comp,invariant_all,← LinearMap.sub_comp,he]
  exact LinearMap.ext (fun x => congrArg f (hj x))

end Parafree.Pro.Cyclic

end

/-!
## Retracting and lifting over the kernel of an integral character
-/

noncomputable section

namespace Parafree.Pro.Cyclic

universe u v w z b

open Relative Finsupp
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {χ : G →* Multiplicative ℤ} {H : Subgroup G}
  {k : Type b} [CommRing k]
  {X : Type v} [AddCommGroup X] [Module k X] [Module k[G] X] [IsScalarTower k k[G] X]
  {Y : Type w} [AddCommGroup Y] [Module k Y] [Module k[G] Y] [IsScalarTower k k[G] Y]
  {Z : Type z} [AddCommGroup Z] [Module k Z] [Module k[G] Z] [IsScalarTower k k[G] Z]

def forget (f : Res k H.subtype X →ₗ[k[H]] Res k H.subtype Y) : X →ₗ[k] Y :=
  (Res.base k H.subtype).symm.toLinearMap.comp
    ((f.restrictScalars k).comp (Res.base k H.subtype).toLinearMap)

theorem inv_forget (f : Res k H.subtype X →ₗ[k[H]] Res k H.subtype Y) :
    invariant H.subtype (forget f) := by
  apply (invariant_iff _ _).mpr
  intro g x
  apply (Res.of k H.subtype (X := Y)).injective
  change f (Res.of k H.subtype (unitVec k (H.subtype g) • x)) =
    Res.of k H.subtype (unitVec k (H.subtype g) • forget f x)
  rw [← Res.vec,← Res.vec,map_smul]
  rfl

theorem relative_retract (H : Subgroup G) (f : X →ₗ[k[G]] Y) (hf : Function.Surjective f)
    (hy : Module.Projective k[H] (Res k H.subtype Y)) :
    ∃ r : X →ₗ[k] f.ker, invariant H.subtype r ∧ ∀ x : f.ker, r x.val = x := by
  let _ := hy
  let F := Res.map H.subtype f
  obtain ⟨b,hb⟩ := F.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Res.surj H.subtype hf))
  let a := (forget b).comp (f.restrictScalars k)
  have he (x : X) : f (a x) = f x := DFunLike.congr_fun hb (Res.of k H.subtype (f x))
  let r : X →ₗ[k] f.ker :=
    (LinearMap.id - a).codRestrict (f.ker.restrictScalars k) (fun x =>
      show f (x-a x) = 0 by rw [map_sub,he,sub_self])
  refine ⟨r,(invariant_iff _ _).mpr (fun g x => ?_),fun x => ?_⟩
  · apply Subtype.ext
    have hc := (invariant_iff _ _).mp (inv_forget b) g (f x)
    change unitVec k (H.subtype g) • x - forget b (f (unitVec k (H.subtype g) • x)) =
      unitVec k (H.subtype g) • (x - forget b (f x))
    rw [map_smul,hc,smul_sub]
  apply Subtype.ext
  change x.val - forget b (f x.val) = _
  rw [LinearMap.mem_ker.mp x.property,map_zero,sub_zero]

theorem relative_lift (H : Subgroup G) (q : Y →ₗ[k[G]] Z) (hq : Function.Surjective q)
    (hx : Module.Projective k[H] (Res k H.subtype X))
    (f : X →ₗ[k] Z) (hf : invariant H.subtype f) :
    ∃ a : X →ₗ[k] Y, invariant H.subtype a ∧ ∀ x, q (a x) = f x := by
  let _ := hx
  obtain ⟨a,ha⟩ := Module.projective_lifting_property (Res.map H.subtype q)
    hf.restrict (Res.surj H.subtype hq)
  exact ⟨forget a,inv_forget _,fun x => DFunLike.congr_fun ha (Res.of k H.subtype x)⟩

end Parafree.Pro.Cyclic

end

/-!
## Correcting an equivariant lift on a direct summand
-/

noncomputable section

namespace Parafree.Pro.Cyclic

universe u v w z b

open Relative Finsupp
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {χ : G →* Multiplicative ℤ} {H : Subgroup G}
  {k : Type b} [CommRing k]
  {X : Type v} [AddCommGroup X] [Module k X] [Module k[G] X] [IsScalarTower k k[G] X]
  {Y : Type w} [AddCommGroup Y] [Module k Y] [Module k[G] Y] [IsScalarTower k k[G] Y]
  {Z : Type z} [AddCommGroup Z] [Module k Z] [Module k[G] Z] [IsScalarTower k k[G] Z]


theorem correct (s : Splitting χ) (hx : Module.Projective k[G] X)
    (J : Submodule k[G] X) (r : X →ₗ[k] J) (hr : invariant χ.ker.subtype r)
    (he : ∀ x : J, r x.val = x) (q : Y →ₗ[k[G]] Z) (g : J →ₗ[k[G]] Z)
    (a : X →ₗ[k] Y) (ha : invariant χ.ker.subtype a) (hq : ∀ x, q (a x) = g (r x)) :
    ∃ b : J →ₗ[k[G]] Y, q.comp b = g := by
  let j := J.subtype.restrictScalars k
  let d := a.comp j - conjugate s.t (a.comp j)
  have hd : invariant χ.ker.subtype d := by
    have hc : invariant χ.ker.subtype (a.comp j) := by
      intro i
      unfold j
      rw [conjugate_comp,ha i,invariant_all]
    intro i
    unfold d
    rw [conjugate_sub,hc i,stable s.t hc i]
  have hqj : (q.restrictScalars k).comp (a.comp j) = g.restrictScalars k := by
    ext x
    change q (a x.val) = g x
    rw [hq,he]
  have hz (x : J) : d x ∈ q.ker := by
    have hh : (q.restrictScalars k).comp d = 0 := by
      unfold d
      rw [LinearMap.comp_sub,← invariant_all q s.t,← conjugate_comp,
        invariant_all,hqj,invariant_all,sub_self]
    exact DFunLike.congr_fun hh x
  let f : J →ₗ[k] q.ker := d.codRestrict (q.ker.restrictScalars k) hz
  have hf : invariant χ.ker.subtype f := by
    apply (invariant_iff _ _).mpr
    intro i x
    exact Subtype.ext ((invariant_iff _ _).mp hd i x)
  obtain ⟨B,hB,hshift⟩ := solve s hx (f.comp r) (fun i => by
    rw [conjugate_comp,hf i,hr i])
  let u := q.ker.subtype.restrictScalars k
  let b := a.comp j + u.comp (B.comp j)
  have hb : invariant χ.ker.subtype b := by
    intro i
    unfold b u j
    rw [conjugate_add,conjugate_comp,conjugate_comp,conjugate_comp,
      invariant_all,invariant_all,hB i,ha i]
  have ht : conjugate s.t b = b := by
    have eh : (conjugate s.t B - B).comp j = f := by
      rw [hshift]
      exact LinearMap.ext (fun x => congrArg f (he x))
    have ev := congrArg (u.comp ·) eh
    change u.comp ((conjugate s.t B - B).comp j) = d at ev
    rw [LinearMap.sub_comp,LinearMap.comp_sub] at ev
    unfold d at ev
    unfold b u j
    rw [conjugate_add,conjugate_comp (f := q.ker.subtype.restrictScalars k),
      conjugate_comp (f := B),invariant_all,invariant_all]
    rw [add_comm]
    exact sub_eq_sub_iff_add_eq_add.mp ev
  have hgen : ∀ g : G, conjugate g b = b := fun i =>
    (conjugate_eq _ _).mpr (Shift.generated (k := k) s b
      (fun x h => (invariant_iff _ _).mp hb ⟨x,h⟩) ((conjugate_eq _ _).mp ht) i)
  refine ⟨linF b hgen, LinearMap.ext (fun x => ?_)⟩
  change q (a x.val + (B x.val).val) = g x
  rw [map_add,LinearMap.mem_ker.mp (B x.val).property,add_zero,hq,he]

end Parafree.Pro.Cyclic

end

/-!
## Projective kernels over an infinite cyclic extension
-/

noncomputable section

namespace Parafree.Pro.Cyclic

universe u v w z b

open Relative Finsupp
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {χ : G →* Multiplicative ℤ} {H : Subgroup G}
  {k : Type b} [CommRing k]
  {X : Type v} [AddCommGroup X] [Module k X] [Module k[G] X] [IsScalarTower k k[G] X]
  {Y : Type w} [AddCommGroup Y] [Module k Y] [Module k[G] Y] [IsScalarTower k k[G] Y]
  {Z : Type z} [AddCommGroup Z] [Module k Z] [Module k[G] Z] [IsScalarTower k k[G] Z]


theorem kernel_projective [_root_.Small.{v} k[G]] (s : Splitting χ)
    (hx : Module.Projective k[G] X)
    (hx' : Module.Projective k[χ.ker] (Res k χ.ker.subtype X))
    (f : X →ₗ[k[G]] Y) (hf : Function.Surjective f)
    (hy : Module.Projective k[χ.ker] (Res k χ.ker.subtype Y)) :
    Module.Projective k[G] f.ker := by
  obtain ⟨r,hr,he⟩ := relative_retract χ.ker f hf hy
  apply Module.Projective.of_lifting_property
  intro B C _ _ _ _ q g hq
  let _ : Module k B := Module.compHom B (algebraMap k k[G])
  let _ : IsScalarTower k k[G] B := IsScalarTower.of_compHom k k[G] B
  let _ : Module k C := Module.compHom C (algebraMap k k[G])
  let _ : IsScalarTower k k[G] C := IsScalarTower.of_compHom k k[G] C
  have ha : invariant χ.ker.subtype ((g.restrictScalars k).comp r) := by
    intro i
    rw [conjugate_comp,hr i,invariant_all]
  obtain ⟨a,hs,h⟩ := relative_lift χ.ker q hq hx' _ ha
  exact correct s hx f.ker r hr he q g a hs h

end Parafree.Pro.Cyclic

end
