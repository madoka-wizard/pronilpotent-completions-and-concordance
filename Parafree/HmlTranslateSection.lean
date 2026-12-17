module

public import Parafree.HmlFoxRelative
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Choosing an equivariant element of a free orbit
-/

noncomputable section

namespace Parafree.Pro.Translate

universe u v w z

open Relative
open scoped MonoidAlgebra

variable {K : Type u} [Group K] {B : Subgroup K} {k : Type v} [Field k] {n : ℕ}
  {X : Type w} [AddCommGroup X] [Module k X] [Module k[K] X] [IsScalarTower k k[K] X]
  {Y : Type z} [AddCommGroup Y] [Module k Y] [Module k[K] Y] [IsScalarTower k k[K] Y]


theorem selector (D : Subgroup K)
    (h : ∀ q : K ⧸ D, ∀ b : B, b.val • q = q → b = 1) :
    ∃ r : K → K, (∀ a x, a ∈ D → r (x*a) = r x) ∧
      ∀ b ∈ B, ∀ x, r (b*x) = b * r x := by
  classical
  let S (q : K ⧸ D) := Set.range fun b : B => b.val • q
  have he (q : K ⧸ D) (b : B) : S (b.val • q) = S q := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a*b,mul_smul a.val b.val q⟩
    rintro ⟨a,rfl⟩
    exact ⟨a*b⁻¹,by dsimp only; rw [Subgroup.coe_mul,Subgroup.coe_inv,← mul_smul,inv_mul_cancel_right]⟩
  let p (q : K ⧸ D) := Classical.epsilon (fun x => x ∈ S q)
  have ex (q : K ⧸ D) : ∃ b : B, b.val • p q = q := by
    have hh : p q ∈ S q := Classical.epsilon_spec ⟨q,⟨1,one_smul K q⟩⟩
    obtain ⟨b,hb⟩ := hh
    exact ⟨b⁻¹,by rw [← hb,Subgroup.coe_inv,inv_smul_smul]⟩
  choose r hr using ex
  have equiv (q : K ⧸ D) (b : B) : r (b.val • q) = b*r q := by
    have hp : p (b.val • q) = p q := by unfold p; rw [he]
    have hu := hr (b.val • q)
    rw [hp] at hu
    apply inv_mul_eq_one.mp
    apply h (p q)
    rw [Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_mul,mul_smul,mul_smul,hr]
    exact (congrArg (fun z => (r (b.val • q)).val⁻¹ • z) hu.symm).trans
      (inv_smul_smul _ _)
  refine ⟨fun x => (r (QuotientGroup.mk x)).val,fun a x ha => ?_,fun b hb x => ?_⟩
  · dsimp only
    rw [QuotientGroup.mk_mul_of_mem x ha]
  exact congrArg Subtype.val (equiv (QuotientGroup.mk x) ⟨b,hb⟩)

end Parafree.Pro.Translate

end

/-!
## Group translates of the standard basis as a basis over the ground ring
-/

noncomputable section

namespace Parafree.Pro.Translate

universe u v w z

open Relative
open scoped MonoidAlgebra

variable {K : Type u} [Group K] {B : Subgroup K} {k : Type v} [CommRing k] {n : ℕ}
  {X : Type w} [AddCommGroup X] [Module k X] [Module k[K] X] [IsScalarTower k k[K] X]
  {Y : Type z} [AddCommGroup Y] [Module k Y] [Module k[K] Y] [IsScalarTower k k[K] Y]


abbrev Row (k : Type v) [CommRing k] (K : Type u) [Group K] (n : ℕ) := Fin n → k[K]

def basisVec (k : Type v) [CommRing k] (i : Fin n) (g : K) : Row k K n := Pi.single i (unitVec k g)

theorem basis_move (i : Fin n) (g h : K) :
    unitVec k g • basisVec k i h = basisVec k i (g*h) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [basisVec,smul_eq_mul]
  simp [basisVec,hj]

theorem on_basis (k : Type v) [CommRing k] (K : Type u) [Group K] (n : ℕ)
    (Q : Row k K n → Prop) (hz : Q 0) (ha : ∀ a b, Q a → Q b → Q (a+b))
    (hs : ∀ (r : k) a, Q a → Q (r • a)) (hb : ∀ i g, Q (basisVec k i g)) :
    ∀ x, Q x := by
  intro x
  have he (i : Fin n) (r : k[K]) : Q (Pi.single i r) := by
    refine ring_induction k (fun t => Q (Pi.single i t)) ?_ ?_ ?_ r
    · exact hb i
    · intro a b h k'
      rw [Pi.single_add]
      exact ha _ _ h k'
    · intro c a h
      rw [Pi.single_smul]
      exact hs _ _ h
  have hh (T : Finset (Fin n)) : Q (∑ i ∈ T, (Pi.single i (x i) : Row k K n)) := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact hz
    | insert i T hi ih => rw [Finset.sum_insert hi]; exact ha _ _ (he _ _) ih
  have hm : (∑ i, (Pi.single i (x i) : Row k K n)) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ h; simp [Ne.symm h]
    simp
  exact hm ▸ hh Finset.univ

def from_basis (f : Fin n → K → X) : Row k K n →ₗ[k] X :=
  ∑ i, (Relative.extend k (f i)).comp (LinearMap.proj i)

omit [Module k[K] X] [IsScalarTower k k[K] X] in
theorem from_basis_apply (f : Fin n → K → X) (i : Fin n) (g : K) :
    from_basis (k := k) f (basisVec k i g) = f i g := by
  rw [from_basis,LinearMap.sum_apply,Finset.sum_eq_single i]
  · change Relative.extend k (f i) (Pi.single (M := fun _ => k[K]) i (unitVec k g) i) = _
    rw [Pi.single_eq_same,Relative.extend_unitVec]
  · intro j _ hj
    simp [basisVec,hj]
  simp

end Parafree.Pro.Translate

end

/-!
## Choosing a finitely generated subgroup supporting the relations
-/

noncomputable section

namespace Parafree.Pro.Translate

universe u v w z

open Relative
open scoped MonoidAlgebra

variable {K : Type u} [Group K] {B : Subgroup K} {k : Type v} [Field k] {n : ℕ}
  {X : Type w} [AddCommGroup X] [Module k X] [Module k[K] X] [IsScalarTower k k[K] X]
  {Y : Type z} [AddCommGroup Y] [Module k Y] [Module k[K] Y] [IsScalarTower k k[K] Y]


open Submodule

def supported (k : Type v) [Field k] (B : Subgroup K) (n : ℕ) : Submodule k (Row k K n) :=
  span k {v | ∃ i : Fin n, ∃ b ∈ B, v = basisVec k i b}

def Supports (B : Subgroup K) (J : Submodule k[K] (Row k K n)) : Prop :=
  ∃ E : Set (Row k K n), span k[K] E = J ∧ E ⊆ supported k B n

theorem finite_support {J : Submodule k[K] (Row k K n)} (h : J.FG) :
    ∃ B : Subgroup K, B.FG ∧ Supports B J := by
  classical
  obtain ⟨E,hE⟩ := h
  let f (z : Fin n × K) := basisVec k z.1 z.2
  have he : (E : Set (Row k K n)) ⊆ span k (Set.range f) := by
    intro x _
    exact on_basis k K n (fun v => v ∈ span k (Set.range f))
      (zero_mem _) (fun _ _ => add_mem) (fun r _ hv => Submodule.smul_mem _ r hv)
      (fun i g => subset_span (Set.mem_range_self (i,g))) x
  obtain ⟨T,ht,ht'⟩ := subset_span_finite_of_subset_span he
  obtain ⟨W,_,hw,hw'⟩ := T.finite_toSet.exists_subset_finite_image_eq
    (f := f) (s := Set.univ) (by rwa [Set.image_univ])
  let B := Subgroup.closure (Prod.snd '' W)
  refine ⟨B,(Subgroup.fg_iff _).mpr ⟨_,rfl,hw.image _⟩,↑E,hE,ht'.trans ?_⟩
  apply SetLike.coe_subset_coe.mpr
  apply Submodule.span_le.mpr
  intro v hv
  rw [← hw'] at hv
  obtain ⟨⟨i,g⟩,hi,rfl⟩ := hv
  exact subset_span ⟨i,g,Subgroup.subset_closure ⟨(i,g),hi,rfl⟩,rfl⟩

theorem Supports.annihilate {f : Row k K n →ₗ[k[K]] X} (h : Supports B f.ker)
    (l : Row k K n →ₗ[k] Y)
    (hl : ∀ g : K, ∀ v ∈ supported k B n, f v = 0 → l (unitVec k g • v) = 0) :
    (f.restrictScalars k).ker ≤ l.ker := by
  obtain ⟨E,hE,he⟩ := h
  intro v hv
  have hv' : v ∈ span k[K] E := hE.symm ▸ (show v ∈ f.ker from hv)
  suffices hh : ∀ a : k[K], l (a • v) = 0 by simpa using hh 1
  clear hv
  induction hv' using Submodule.span_induction with
  | mem x hx =>
    have hz : f x = 0 := LinearMap.mem_ker.mp (hE ▸ subset_span hx)
    intro a
    refine ring_induction k (fun t => l (t • x) = 0) (fun g => hl g x (he hx) hz)
      (fun r s hr hs => ?_) (fun c r hr => ?_) a
    · rw [add_smul,map_add,hr,hs,zero_add]
    rw [smul_assoc,map_smul,hr,smul_zero]
  | zero => intro a;rw [smul_zero,map_zero]
  | add x y _ _ ih ik => intro a;rw [smul_add,map_add,ih,ik,zero_add]
  | smul a x _ ih => intro b;rw [← mul_smul];exact ih _

end Parafree.Pro.Translate

end

/-!
## Linear maps obtained by changing the section on each coset
-/

noncomputable section

namespace Parafree.Pro.Translate

universe u v w z

open Relative
open scoped MonoidAlgebra

variable {K : Type u} [Group K] {B : Subgroup K} {k : Type v} [Field k] {n : ℕ}
  {X : Type w} [AddCommGroup X] [Module k X] [Module k[K] X] [IsScalarTower k k[K] X]
  {Y : Type z} [AddCommGroup Y] [Module k Y] [Module k[K] Y] [IsScalarTower k k[K] Y]


variable {f : Row k K n →ₗ[k[K]] X}

theorem maps (a : K → X →ₗ[k] Y) (ha : ∀ g b, b ∈ B → a (g*b) = a g) :
    ∃ l : Row k K n →ₗ[k] Y,
      (∀ i g, l (basisVec k i g) = a g (f (basisVec k i g))) ∧
      ∀ g, ∀ v ∈ supported k B n, l (unitVec k g • v) = a g (unitVec k g • f v) := by
  let l := from_basis (k := k) (fun i g => a g (f (basisVec k i g)))
  have he (i g) : l (basisVec k i g) = a g (f (basisVec k i g)) := from_basis_apply _ _ _
  refine ⟨l,he,fun g v hv => ?_⟩
  induction hv using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨i,b,hb,rfl⟩ := hv
    rw [basis_move,he,ha _ _ hb,← map_smul,basis_move]
  | zero => rw [map_zero,smul_zero,map_zero,smul_zero,map_zero]
  | add v w _ _ ih ik =>
    rw [smul_add,map_add,ih,ik,map_add,smul_add,map_add]
  | smul r v _ ih =>
    rw [scalar_swap r _ v,map_smul l r,ih,f.map_smul_of_tower r v]
    rw [scalar_swap r _ (f v),map_smul (a g) r]

omit [Module k[K] Y] [IsScalarTower k k[K] Y] in
theorem maps_eq (l m : Row k K n →ₗ[k] Y)
    (h : ∀ i g, l (basisVec k i g) = m (basisVec k i g)) : l = m :=
  LinearMap.ext (on_basis k K n _ (by rw [map_zero,map_zero])
    (fun x y hx hy => by rw [map_add,map_add,hx,hy])
    (fun r x hx => by rw [map_smul,map_smul,hx]) h)

theorem conjugate_smul (b g : K) (l : X →ₗ[k] Y) (x : X) :
    conjugate (b*g) l (unitVec k b • x) = unitVec k b • conjugate g l x := by
  rw [conjugate_mul,conjugate_apply,← mul_smul,← unitVec_mul,inv_mul_cancel,unitVec_one,one_smul]

theorem descent (hf : Function.Surjective f) (h : Supports B f.ker)
    (a : K → X →ₗ[k] Y) (ha : ∀ g b, b ∈ B → a (g*b) = a g) :
    ∃ w : X →ₗ[k] Y, ∀ i g, w (f (basisVec k i g)) = a g (f (basisVec k i g)) := by
  obtain ⟨l,hl,hh⟩ := maps (f := f) a ha
  have he := h.annihilate l (fun g v hv hz => by rw [hh g v hv,hz,smul_zero,map_zero])
  obtain ⟨w,hw⟩ := Fractions.DScalar.descend (ρ := RingHom.id k)
    (g := f.restrictScalars k) hf l he
  exact ⟨w,fun i g => (hw _).trans (hl i g)⟩

end Parafree.Pro.Translate

end

/-!
## Splitting over the subgroup by translating the presentation
-/

noncomputable section

namespace Parafree.Pro.Translate

universe u v w z

open Relative
open scoped MonoidAlgebra

variable {K : Type u} [Group K] {B : Subgroup K} {k : Type v} [Field k] {n : ℕ}
  {X : Type w} [AddCommGroup X] [Module k X] [Module k[K] X] [IsScalarTower k k[K] X]
  {Y : Type z} [AddCommGroup Y] [Module k Y] [Module k[K] Y] [IsScalarTower k k[K] Y]


theorem section_on_subgroup {f : Row k K n →ₗ[k[K]] X}
    (hf : Function.Surjective f) (h : Supports B f.ker)
    (α : K ≃* K) (A : X ≃ₗ[k] X)
    (ha : ∀ g x, A (unitVec k g • x) = unitVec k (α g) • A x)
    (hfree : ∀ q : K ⧸ B.map α.toMonoidHom, ∀ b : B, b.val • q = q → b = 1)
    (q : Y →ₗ[k[K]] X) (hq : Function.Surjective q) :
    ∃ w : X →ₗ[k] Y, invariant B.subtype w ∧ ∀ x, q (w x) = x := by
  obtain ⟨r,hr,he⟩ := selector _ hfree
  obtain ⟨l,hl⟩ := (q.restrictScalars k).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hq)
  let a (g : K) := (conjugate (r (α g)) l).comp A.toLinearMap
  have hc : ∀ g b, b ∈ B → a (g*b) = a g := by
    intro g b hb
    unfold a
    rw [map_mul,hr (α b) (α g) (Subgroup.mem_map.mpr ⟨_,hb,rfl⟩)]
  obtain ⟨w,hw⟩ := descent hf h a hc
  have eq (x) : q (w x) = A x := by
    obtain ⟨v,rfl⟩ := hf x
    have hh : (q.restrictScalars k).comp (w.comp (f.restrictScalars k)) =
        A.toLinearMap.comp (f.restrictScalars k) := by
      apply maps_eq
      intro i g
      change q (w (f (basisVec k i g))) = A (f (basisVec k i g))
      rw [hw]
      change q (conjugate (r (α g)) l (A _)) = _
      rw [conjugate_apply,map_smul]
      have hq' (x : X) : q (l x) = x := DFunLike.congr_fun hl _
      rw [hq',← mul_smul,← unitVec_mul,mul_inv_cancel,unitVec_one,one_smul]
    exact DFunLike.congr_fun hh v
  have hh (t : K) (ht : α t ∈ B) (x : X) :
      w (unitVec k t • x) = unitVec k (α t) • w x := by
    obtain ⟨v,rfl⟩ := hf x
    refine on_basis k K n (fun v =>
      w (unitVec k t • f v) = unitVec k (α t) • w (f v)) ?_ ?_ ?_ ?_ v
    · simp
    · intro v u hv hu
      rw [map_add,smul_add,map_add,hv,hu,map_add,smul_add]
    · intro c v hv
      rw [f.map_smul_of_tower,scalar_swap,map_smul,hv,map_smul,scalar_swap]
    intro i g
    rw [← map_smul,basis_move,hw,hw]
    change conjugate (r (α (t*g))) l (A (f (basisVec k i (t*g)))) =
      unitVec k (α t) • conjugate (r (α g)) l (A (f (basisVec k i g)))
    rw [map_mul,he _ ht,← basis_move,map_smul,ha,conjugate_smul]
  refine ⟨w.comp A.symm.toLinearMap,(invariant_iff _ _).mpr ?_,fun x =>
    (eq (A.symm x)).trans (A.apply_symm_apply x)⟩
  intro b x
  obtain ⟨t,ht⟩ := α.surjective (B.subtype b)
  obtain ⟨v,rfl⟩ := A.surjective x
  change w (A.symm (unitVec k (B.subtype b) • A v)) = unitVec k (B.subtype b) • w (A.symm (A v))
  rw [← ht,← ha,A.symm_apply_apply,A.symm_apply_apply]
  exact hh t (ht.symm ▸ b.property) v

end Parafree.Pro.Translate

end
