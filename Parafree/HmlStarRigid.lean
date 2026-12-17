module

public import Parafree.HmlStarVertices
public import Parafree.AffineTree
public import Parafree.ProGauge
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Projection back to a group is injective on the stabilizers
-/

noncomputable section

namespace Parafree.Adic.Star

open Monoid.CoprodI MulAction
open scoped Classical

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]


open Vertex

theorem leaf_mark (i : ι) (w : Word B) (h : w.fstIdx ≠ some i) :
    leaf i w h = mark i w.prod⁻¹ := by
  rw [mark,inv_inv,word_prod,hub_of_ne i w h]

theorem fixed_core {g : Monoid.CoprodI B} {w : Word B} (he : act g (core w) = core w) :
    g = 1 := by
  have hw : turn g w = w := Vertex.core.inj he
  have h := congrArg Word.prod hw
  rwa [turn,prod_word,mul_eq_left,inv_eq_one] at h

theorem fixed_mark {i : ι} {g h : Monoid.CoprodI B} (he : act g (mark i h) = mark i h) :
    ∃ a : B i, h⁻¹ * g * h = of a := by
  rw [act_mark,mark_eq] at he
  rwa [mul_assoc]

variable {K : Type} [Group K] (C : ι → Subgroup K)

abbrev Product (C : ι → Subgroup K) := Monoid.CoprodI fun i => ↥(C i)

def proj : Product C →* K := Monoid.CoprodI.lift fun i => (C i).subtype

theorem proj_of (i : ι) (a : C i) :
    proj C (of (M := fun j => ↥(C j)) (i := i) a) = a.val := by
  simp [proj]

theorem fixed_one (v : Vertex fun i => ↥(C i)) (g : Product C)
    (he : act g v = v) (hg : proj C g = 1) : g = 1 := by
  cases v with
  | core w => exact fixed_core he
  | leaf i w hw =>
    rw [leaf_mark] at he
    obtain ⟨a,ha⟩ := fixed_mark he
    have hh := congrArg (proj C) ha
    rw [proj_of, map_mul, map_mul, map_inv,hg,mul_one,inv_mul_cancel] at hh
    have ha' : a = 1 := Subtype.ext hh.symm
    rw [ha',map_one,mul_assoc,inv_mul_eq_one,eq_comm,mul_eq_right] at ha
    exact ha

end Parafree.Adic.Star

end

/-!
## Commuting pairs and cyclic subgroups of a group without torsion
-/

noncomputable section

namespace Parafree.Adic.Star

open Monoid.CoprodI MulAction
open scoped Classical

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]


variable {K A : Type} [Group K] [Group A]

theorem abelian_free_cyclic [IsFreeGroup A] [IsMulCommutative A] : IsCyclic A := by
  have hs : Subsingleton (IsFreeGroup.Generators A) := by
    constructor
    intro x y
    by_contra hn
    let P := Equiv.Perm (Fin 3)
    let u : P := Equiv.swap 0 1
    let v : P := Equiv.swap 1 2
    let f : IsFreeGroup.Generators A → P := fun i => if i = x then u else v
    have hc := congrArg (IsFreeGroup.lift f) (mul_comm' (IsFreeGroup.of x) (IsFreeGroup.of y))
    rw [map_mul,map_mul,IsFreeGroup.lift_of,IsFreeGroup.lift_of,
      show f x = u from if_pos rfl,show f y = v from if_neg (Ne.symm hn)] at hc
    exact (by decide : (2 : Fin 3) ≠ 0) (congrArg (fun t : P => t 1) hc)
  rcases isEmpty_or_nonempty (IsFreeGroup.Generators A) with h | h
  · exact isCyclic_of_injective (IsFreeGroup.toFreeGroup A).toMonoidHom
      (IsFreeGroup.toFreeGroup A).injective
  obtain ⟨x⟩ := h
  let _ : Unique (IsFreeGroup.Generators A) := ⟨⟨x⟩,fun _ => hs.elim _ _⟩
  exact isCyclic_of_injective (IsFreeGroup.toFreeGroup A).toMonoidHom
    (IsFreeGroup.toFreeGroup A).injective

theorem cyclic_inj [IsCyclic A] (hf : NoFiniteSubgroups K) (f : A →* K) {c : A} (hc : f c ≠ 1) :
    Function.Injective f := by
  obtain ⟨a,ha⟩ : ∃ a : A, ∀ b : A, b ∈ Subgroup.zpowers a := IsCyclic.exists_generator
  have hna : f a ≠ 1 := by
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp (ha c)
    exact fun h => hc (by rw [← hm,map_zpow,h,one_zpow])
  apply (injective_iff_map_eq_one f).mpr
  intro b hb
  obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha b)
  by_cases hm : m = 0
  · rw [hm,zpow_zero]
  have ho : IsOfFinOrder (f a) := isOfFinOrder_iff_zpow_eq_one.mpr
    ⟨m,hm,by rw [← map_zpow,hb]⟩
  exact (hna (Subgroup.zpowers_eq_bot.mp (hf _ ho.finite_zpowers.to_subtype))).elim

end Parafree.Adic.Star

end

/-!
## Trivial centralizers in the kernel of the free product projection
-/

noncomputable section

namespace Parafree.Adic.Star

open Monoid.CoprodI MulAction
open scoped Classical

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]


variable {K : Type} [Group K] (C : ι → Subgroup K)

/-- Even when the summands need not be free, a subgroup whose image under
the projection lies in an infinite cyclic subgroup acts with free stabilizers. -/
theorem free_over (hf : NoFiniteSubgroups K) (A : Subgroup (Product C)) (k : K)
    (hin : A ≤ (Subgroup.zpowers k).comap (proj C)) : IsFreeGroup A := by
  let _ := MulAction.compHom (Vertex (fun i => ↥(C i))) A.subtype
  obtain ⟨actE, hc, he⟩ := edges A.subtype A.subtype_injective
  apply RootedTree.isFreeGroup _ hc _ he
  intro v
  let H := stabilizer A v
  let f := (proj C).comp (A.subtype.comp H.subtype)
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro g hg
    exact Subtype.ext (Subtype.ext (fixed_one C v g.val.val
      (mem_stabilizer_iff.mp g.property) hg))
  let t := f.codRestrict (Subgroup.zpowers k) (fun g => hin g.val.property)
  have ht : IsCyclic H := isCyclic_of_injective t (fun _ _ h => hi (congrArg Subtype.val h))
  have hs : IsFreeGroup (⊤ : Subgroup H) := (hf.of_injective f hi).free_cyclic _
    (isCyclic_of_injective _ (Subgroup.subtype_injective _))
  exact IsFreeGroup.ofMulEquiv (Subgroup.topEquiv (G := H))

theorem rigid (hf : NoFiniteSubgroups K) : Pro.RigidKernel (proj C) := by
  intro c a b hc ha hb h
  let d := b⁻¹ * a
  have hd : proj C d = 1 := by unfold d;rw [map_mul,map_inv,ha,hb,inv_one,one_mul]
  have hdc : d * c = c * d := by
    have hh := congrArg (fun x => b⁻¹ * x * a) h
    simpa [d,mul_assoc] using hh
  let A := Subgroup.closure ({d,c} : Set (Product C))
  have hs : IsMulCommutative A := Subgroup.isMulCommutative_closure (by
    rintro x (rfl|rfl) y (rfl|rfl)
    · rfl
    · exact hdc
    · exact hdc.symm
    · rfl)
  have hf' : IsFreeGroup A := free_over C hf A (proj C c) ((Subgroup.closure_le _).mpr (by
    rintro x (rfl|rfl)
    · exact show proj C d ∈ Subgroup.zpowers _ by rw [hd];exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _))
  let _ : IsCyclic A := abelian_free_cyclic
  let d' : A := ⟨d,Subgroup.subset_closure (by simp)⟩
  let c' : A := ⟨c,Subgroup.subset_closure (by simp)⟩
  let f := (proj C).comp A.subtype
  have h1 : d' = 1 := cyclic_inj hf f (c := c') hc (hd.trans (map_one f).symm)
  exact (inv_mul_eq_one.mp (show b⁻¹ * a = 1 from congrArg Subtype.val h1)).symm

end Parafree.Adic.Star

end
