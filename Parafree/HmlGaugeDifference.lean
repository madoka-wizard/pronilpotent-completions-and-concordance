module

public import Parafree.ProGauge
public import Parafree.HmlPrimeCover
public import Parafree.ProStraighten
public import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Extending Pro.gauge_limit to arbitrary primes using primeExhaust
-/

noncomputable section

namespace Parafree.Adic.Patching

universe u v w z b

open Almost MulAction Pro.Homology.Revised.Genus
open Pro (RigidKernel)

variable {K : Type u} [Group K] {V : Type v} [MulAction K V]
  {F : Type b} [Group F] {π : F →* K}
  {I : Type w} [MulAction K I] {Z : Type z}

theorem prime_gauge {p : ℕ} (hp : p.Prime) [Finite Z] [Countable K] (W : World K V I Z)
    (C : ActionLift π V) (hf : NoFiniteSubgroups K) (hr : ResiduallyP K p)
    (hπ : Function.Surjective π) (hu : RigidKernel π) :
    ∃ σ : K →* F, C.Solves (MonoidHom.id K) σ := by
  obtain ⟨S,hs,h⟩ := primeExhaust W C hf hp hr hπ
  choose idx hi using h
  let f (g : K) := (S (idx g)).lift ⟨g,hi g⟩
  have he (g : K) (n : ℕ) (hn : g ∈ (S n).group) : f g = (S n).lift ⟨g,hn⟩ := by
    rcases le_total n (idx g) with hle | hle
    · exact (hs _ _ hle).2 g hn (hi g)
    exact ((hs _ _ hle).2 g (hi g) hn).symm
  have hm (g k : K) : f (g*k) = f g * f k := by
    let n := max (idx g) (idx k)
    have hg : g ∈ (S n).group := (hs _ _ (le_max_left _ _)).1 (hi g)
    have hk : k ∈ (S n).group := (hs _ _ (le_max_right _ _)).1 (hi k)
    rw [he _ n ((S n).group.mul_mem hg hk),he _ n hg,he _ n hk]
    exact map_mul (S n).lift ⟨_,hg⟩ ⟨_,hk⟩
  let σ := MonoidHom.mk' f hm
  have hσ (g : K) : π (σ g) = g := (S (idx g)).solves.proj ⟨_,hi g⟩
  choose A ha hc using fun n => (S n).solves.gauge
  have hC (v : V) (g : K) (hg : g • v = v) (n : ℕ) (hn : g ∈ (S n).group) :
      A n v * C.val g v = σ g * A n v := by
    have hh : A n (g • v) * C.val g v = (S n).lift ⟨g,hn⟩ * A n v := hc n ⟨g,hn⟩ v
    rw [hg,← he _ n hn] at hh
    exact hh
  refine ⟨σ,C.solves_of_stabilizers σ hσ ?_⟩
  intro v
  by_cases hn : ∃ g : K, g ≠ 1 ∧ g • v = v
  · obtain ⟨g,hg,hgv⟩ := hn
    refine ⟨A (idx g) v,ha _ _,?_⟩
    intro k hk
    let n := max (idx g) (idx k)
    have hg' : g ∈ (S n).group := (hs _ _ (le_max_left _ _)).1 (hi g)
    have hk' : k ∈ (S n).group := (hs _ _ (le_max_right _ _)).1 (hi k)
    have eq : A (idx g) v = A n v := by
      apply hu (C.val g v) _ _ (by rw [C.proj];exact hg) (ha _ _) (ha _ _)
      rw [hC v g hgv _ (hi g),hC v g hgv n hg',mul_inv_cancel_right,mul_inv_cancel_right]
    rw [eq]
    exact hC v k hk n hk'
  refine ⟨1,map_one _,fun g hg => ?_⟩
  have h1 : g = 1 := Classical.byContradiction fun h => hn ⟨_,h,hg⟩
  simp [h1]

end Parafree.Adic.Patching

end

/-!
## Extending an action lift across orbits with cyclic stabilizers
-/

noncomputable section

namespace Parafree.Adic.Patching

open Almost MulAction
open Pro (RigidKernel)

variable {K V X F I Z : Type} [Group K] [MulAction K V] [MulAction K X]
  [Group F] {π : F →* K} [MulAction K I] {p : ℕ}

/-- The orbits paired between the given set and the vertex set.
The remaining orbits are free on the left and have cyclic stabilizers on the right. -/
structure Matching (K X V : Type) [Group K] [MulAction K X] [MulAction K V] where
  J : Type
  left : J → X
  right : J → V
  left_inj : Function.Injective left
  inj : Function.Injective right
  move : K → J → J
  lmove : ∀ a i, left (move a i) = a • left i
  rmove : ∀ a i, right (move a i) = a • right i
  free : ∀ x ∉ Set.range left, ∀ a : K, a • x = x → a = 1
  cyc : ∀ v ∉ Set.range right, IsCyclic (stabilizer K v)

namespace Matching

variable (B : Matching K X V)

theorem in_range (a : K) (v : V) : a • v ∈ Set.range B.right ↔ v ∈ Set.range B.right := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨B.move a⁻¹ i,by rw [B.rmove,hi,inv_smul_smul]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨B.move a i,B.rmove _ _⟩

abbrev Other := {v : V // v ∉ Set.range B.right}

instance : MulAction K B.Other where
  smul a v := ⟨a • v.val,mt (B.in_range a _).mp v.property⟩
  one_smul v := Subtype.ext (one_smul K v.val)
  mul_smul a b v := Subtype.ext (mul_smul a b v.val)

theorem lift_other (hf : NoFiniteSubgroups K) (hπ : Function.Surjective π) :
    Nonempty (ActionLift π B.Other) := by
  apply actionLift_nonempty hπ
  intro v
  apply hf.free_cyclic
  have he : stabilizer K v = stabilizer K v.val := by
    apply SetLike.ext
    intro g
    rw [mem_stabilizer_iff,mem_stabilizer_iff]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  rw [he]
  exact B.cyc _ v.property

theorem extend (C : ActionLift π X) (hf : NoFiniteSubgroups K) (hπ : Function.Surjective π) :
    ∃ D : ActionLift π V, ∀ (a : K) i, D.val a (B.right i) = C.val a (B.left i) := by
  classical
  obtain ⟨U⟩ := B.lift_other hf hπ
  let d (a : K) (v : V) := if h : v ∈ Set.range B.right then C.val a (B.left h.choose)
    else U.val a ⟨v,h⟩
  have hd (a : K) (i : B.J) : d a (B.right i) = C.val a (B.left i) := by
    have h : B.right i ∈ Set.range B.right := Set.mem_range_self _
    rw [show d a (B.right i) = _ from dif_pos h,B.inj h.choose_spec]
  have hu (a : K) (v : B.Other) : d a v.val = U.val a v := dif_neg v.property
  refine ⟨⟨d,?_,?_⟩,hd⟩
  · intro a v
    unfold d
    split
    · exact C.proj _ _
    · exact U.proj _ _
  · intro a b v
    by_cases h : v ∈ Set.range B.right
    · obtain ⟨i,rfl⟩ := h
      rw [hd,← B.rmove,hd,hd,B.lmove,C.mul]
    let t : B.Other := ⟨v,h⟩
    change d (a*b) t.val = d a (b • t).val * d b t.val
    rw [hu,hu,hu,U.mul]

include B in
theorem solve [Countable K] [Finite Z] (hp : p.Prime) (W : World K V I Z)
    (C : ActionLift π X) (hf : NoFiniteSubgroups K) (hr : ResiduallyP K p)
    (hπ : Function.Surjective π) (hu : RigidKernel π) :
    ∃ σ : K →* F, C.Solves (MonoidHom.id K) σ := by
  obtain ⟨D,hd⟩ := B.extend C hf hπ
  obtain ⟨σ,hs,⟨q,hq,he⟩⟩ := prime_gauge hp W D hf hr hπ hu
  refine ⟨σ,C.solves_of_stabilizers σ hs ?_⟩
  intro x
  by_cases hx : x ∈ Set.range B.left
  · obtain ⟨i,rfl⟩ := hx
    refine ⟨q (B.right i),hq _,fun a ha => ?_⟩
    have hm : B.left (B.move a i) = B.left i := (B.lmove _ _).trans ha
    have h' := he a (B.right i)
    change q (a • B.right i) * D.val a (B.right i) = σ a * q (B.right i) at h'
    rw [← B.rmove,B.left_inj hm,hd] at h'
    exact h'
  · refine ⟨1,map_one _,fun a ha => ?_⟩
    rw [B.free _ hx a ha,MonoidHom.id_apply,C.one,map_one]

end Matching

end Parafree.Adic.Patching

end

/-!
## Affine extension attached to lifts of point differences
-/

noncomputable section

namespace Parafree.Adic.Patching

open Almost MulAction Relative
open scoped MonoidAlgebra
open Pro (Aff direction transVec trans_mul RigidKernel NoFixedVector aff_rigid)

variable {K V X I Z : Type} [Group K] [MulAction K V] [MulAction K X]
  [MulAction K I] {p : ℕ} {k : Type} [CommRing k]
  {Y T : Type} [AddCommGroup Y] [Module k[K] Y] [AddCommGroup T] [Module k[K] T]

variable (f : Y →ₗ[k[K]] T) (w : X → Y)

/-- An affine map lifting the given coboundary on the point set. -/
def lifts : Subgroup (Aff k K Y) where
  carrier := {a | ∀ x : X, f (transVec a) + unitVec k a.right • f (w x) = f (w (a.right • x))}
  one_mem' := by
    intro x
    change f 0 + unitVec k (1 : K) • f (w x) = f (w ((1 : K) • x))
    rw [map_zero,zero_add,unitVec_one,one_smul,one_smul]
  mul_mem' {a b} ha hb x := by
    change f (transVec (a*b)) + unitVec k (a.right*b.right) • f (w x) =
      f (w ((a.right*b.right) • x))
    rw [trans_mul,map_add,map_smul,unitVec_mul,mul_smul,add_assoc,← smul_add,
      hb x,ha _,mul_smul]
  inv_mem' {a} ha x := by
    have hh := trans_mul a⁻¹ a
    rw [inv_mul_cancel] at hh
    have hc : transVec a⁻¹ + unitVec k (a⁻¹).right • transVec a = (0 : Y) := hh.symm
    have he := ha ((a⁻¹).right • x)
    have ht : (a⁻¹).right = a.right⁻¹ := rfl
    rw [ht,smul_inv_smul] at he
    change f (transVec a⁻¹) + unitVec k (a⁻¹).right • f (w x) = _
    rw [← he,smul_add,← add_assoc,← map_smul,← map_add,hc,map_zero,zero_add,ht,
      ← mul_smul,← unitVec_mul,inv_mul_cancel,unitVec_one,one_smul]

abbrev projection : lifts f w →* K := (direction k K Y).comp (lifts f w).subtype

theorem rigid_lifts (hy : NoFixedVector k K Y) : RigidKernel (projection f w) := by
  intro c a b hc ha hb he
  exact Subtype.ext (aff_rigid hy c.val a.val b.val hc ha hb (congrArg Subtype.val he))

def Consistent : Prop := ∀ (a : K) (x y : X),
  f (w (a • x)) - f (w (a • y)) = unitVec k a • (f (w x) - f (w y))

def raw (a : K) (x : X) : Aff k K Y :=
  ⟨Multiplicative.ofAdd (w (a • x) - unitVec k a • w x),a⟩

theorem raw_mem (h : Consistent f w) (a : K) (x : X) : raw w a x ∈ lifts f w := by
  intro y
  change f (w (a • x) - unitVec k a • w x) + unitVec k a • f (w y) = f (w (a • y))
  have he := h a x y
  rw [map_sub,map_smul]
  rw [smul_sub] at he
  rw [← sub_add_cancel (f (w (a • x))) (f (w (a • y))),he]
  abel

def canonical (h : Consistent f w) : ActionLift (projection f w) X where
  val a x := ⟨raw w a x,raw_mem f w h a x⟩
  proj _ _ := rfl
  mul a b x := by
    apply Subtype.ext
    refine SemidirectProduct.ext ?_ rfl
    apply Multiplicative.toAdd.injective
    change w ((a*b) • x) - unitVec k (a*b) • w x =
      transVec (raw w a (b • x) * raw w b x)
    rw [trans_mul]
    change _ = w (a • b • x) - unitVec k a • w (b • x) +
      unitVec k a • (w (b • x) - unitVec k b • w x)
    rw [unitVec_mul,mul_smul,mul_smul,smul_sub,sub_add_sub_cancel]

theorem onto [Nonempty X] (h : Consistent f w) : Function.Surjective (projection f w) :=
  fun a => ⟨_,(canonical f w h).proj a (Classical.arbitrary X)⟩

end Parafree.Adic.Patching

end

/-!
## Compatible lifting of all differences over the relative vertex set
-/

noncomputable section

namespace Parafree.Adic.Patching

open Almost MulAction Relative
open scoped MonoidAlgebra
open Pro (Aff direction transVec trans_mul RigidKernel NoFixedVector aff_rigid)

variable {K V X I Z : Type} [Group K] [MulAction K V] [MulAction K X]
  [MulAction K I] {p : ℕ} {k : Type} [CommRing k]
  {Y T : Type} [AddCommGroup Y] [Module k[K] Y] [AddCommGroup T] [Module k[K] T]

theorem difference_lift [Countable K] [Finite Z] [Nonempty X]
    (hp : p.Prime) (W : World K V I Z) (B : Matching K X V)
    (hf : NoFiniteSubgroups K) (hr : ResiduallyP K p)
    (hy : NoFixedVector k K Y) (f : Y →ₗ[k[K]] T) (hs : Function.Surjective f)
    (d : X → T) (hd : ∀ (a : K) (x y : X),
      d (a • x) - d (a • y) = unitVec k a • (d x - d y)) :
    ∃ b : X → Y, (∀ x, f (b x) = d x) ∧
      ∀ (a : K) (x y : X), b (a • x) - b (a • y) = unitVec k a • (b x - b y) := by
  choose w hw using fun x => hs (d x)
  have hc : Consistent f w := fun a x y => by simp only [hw,hd]
  obtain ⟨σ,hσ,⟨q,hq,he⟩⟩ := B.solve hp W (canonical f w hc) hf hr
    (onto f w hc) (rigid_lifts f w hy)
  have h₁ (x : X) : (q x).val.right = 1 := hq x
  have h₂ (a : K) : (σ a).val.right = a := hσ a
  let b (x : X) := transVec (q x).val + w x
  have hb (a : K) (x : X) : b (a • x) = transVec (σ a).val + unitVec k a • b x := by
    have hu := congrArg (fun z : lifts f w => transVec z.val) (he a x)
    change transVec ((q (a • x)).val * raw w a x) = transVec ((σ a).val * (q x).val) at hu
    rw [trans_mul,trans_mul,h₁,h₂,unitVec_one,one_smul] at hu
    change transVec (q (a • x)).val + (w (a • x) - unitVec k a • w x) = _ at hu
    rw [← add_sub_assoc,sub_eq_iff_eq_add] at hu
    unfold b
    rw [hu,smul_add,add_assoc]
  refine ⟨b,fun x => ?_,fun a x y => ?_⟩
  · have u := (q x).property x
    rw [h₁,one_smul,unitVec_one,one_smul] at u
    exact (map_add f _ _).trans (u.trans (hw x))
  · rw [hb,hb,add_sub_add_left_eq_sub,smul_sub]

end Parafree.Adic.Patching

end
