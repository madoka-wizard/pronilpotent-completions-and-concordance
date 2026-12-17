module

public import Parafree.AffineTree
public import Parafree.HmlStarRigid
public import Parafree.HmlGaugeDifference
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Signed paths and fixed points of actions on oriented trees
-/

noncomputable section

namespace Parafree.Adic.Star

open Monoid.CoprodI MulAction
open scoped Classical

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]


open Finsupp

variable {V K : Type} [Group K] (T : RootedTree V)

def path (v : V) : T.Edge →₀ ℤ :=
  (T.potential (1 : Multiplicative (T.Edge →₀ ℤ))
    (fun e => Multiplicative.ofAdd (single e 1)) v).toAdd

theorem path_edge (e : T.Edge) : path T (T.dst e) = path T (T.src e) + single e 1 := by
  unfold path
  rw [T.potential_edge]
  rfl

theorem path_injective : Function.Injective (path T) := by
  intro v w h
  let f (x : V) : ℤ := if x = v then 1 else 0
  let D := liftAddHom (fun e : T.Edge => AddMonoidHom.mulRight (f (T.dst e) - f (T.src e)))
  let P (x : V) := D (path T x) - f x
  have he (e : T.Edge) : P (T.src e) = P (T.dst e) := by
    unfold P
    rw [path_edge,map_add]
    have hD : D (single e 1) = f (T.dst e) - f (T.src e) := by
      unfold D
      rw [liftAddHom_apply_single]
      exact one_mul _
    rw [hD]
    omega
  have hp := (T.constant_of_edges P he v).trans (T.constant_of_edges P he w).symm
  unfold P at hp
  rw [h,sub_right_inj] at hp
  by_contra hn
  simp [f,Ne.symm hn] at hp

variable [MulAction K V] [MulAction K T.Edge] (hc : T.Compatible K)

include hc in
theorem path_diff (g : K) (e : T.Edge) {v w : V} (hv : g • v = v) (hw : g • w = w) :
    (path T v - path T w) (g • e) = (path T v - path T w) e := by
  let f (x : V) := path T (g • x) (g • e) - path T x e
  have he (d : T.Edge) : f (T.src d) = f (T.dst d) := by
    unfold f
    rw [← hc.dst_smul,← hc.src_smul,path_edge,path_edge,Finsupp.add_apply,Finsupp.add_apply]
    have hs : single (g • d) (1 : ℤ) (g • e) = single d 1 e := by
      by_cases h : e = d
      · subst e;rw [single_eq_same,single_eq_same]
      · rw [single_eq_of_ne ((MulAction.injective g).ne h),single_eq_of_ne h]
    rw [hs]
    omega
  have hp := (T.constant_of_edges f he v).trans (T.constant_of_edges f he w).symm
  unfold f at hp
  rw [hv,hw] at hp
  rw [Finsupp.sub_apply,Finsupp.sub_apply]
  omega

include hc in
theorem unique_fixed (hf : NoFiniteSubgroups K) (he : ∀ e : T.Edge, stabilizer K e = ⊥)
    {g : K} (hg : g ≠ 1) {v w : V} (hv : g • v = v) (hw : g • w = w) : v = w := by
  apply path_injective T
  apply sub_eq_zero.mp
  ext e
  by_contra hn
  let S := (path T v - path T w).support
  have hs (a : Subgroup.zpowers g) : a.val • e ∈ S := by
    apply Finsupp.mem_support_iff.mpr
    rw [path_diff T hc _ _
      (mem_stabilizer_iff.mp ((Subgroup.zpowers_le.mpr (mem_stabilizer_iff.mpr hv)) a.property))
      (mem_stabilizer_iff.mp ((Subgroup.zpowers_le.mpr (mem_stabilizer_iff.mpr hw)) a.property))]
    exact hn
  let f (a : Subgroup.zpowers g) : S := ⟨_,hs a⟩
  have hi : Function.Injective f := by
    intro a b h
    have hh : a.val • e = b.val • e := congrArg Subtype.val h
    have hb : b.val⁻¹ * a.val ∈ stabilizer K e :=
      mem_stabilizer_iff.mpr (by rw [mul_smul,inv_smul_eq_iff,hh])
    rw [he,Subgroup.mem_bot,inv_mul_eq_one] at hb
    exact Subtype.ext hb.symm
  exact hg (Subgroup.zpowers_eq_bot.mp (hf _ (Finite.of_injective f hi)))

end Parafree.Adic.Star

end

/-!
## The free product of point stabilizers with auxiliary cyclic factors
-/

noncomputable section

namespace Parafree.Adic.Star

open Monoid.CoprodI MulAction
open scoped Classical

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]


variable {K V : Type} [Group K] [MulAction K V]

def factors (K V : Type) [Group K] [MulAction K V] : V ⊕ K → Subgroup K
  | .inl v => stabilizer K v
  | .inr k => Subgroup.zpowers k

abbrev D (K V : Type) [Group K] [MulAction K V] := Product (factors K V)
abbrev Y (K V : Type) [Group K] [MulAction K V] := Vertex fun i => ↥(factors K V i)

def letter (i : V ⊕ K) : factors K V i →* D K V :=
  of (M := fun j => ↥(factors K V j)) (i := i)

def liftPoint (v : V) (k : K) : D K V :=
  if h : k ∈ stabilizer K v then letter (.inl v) ⟨k,h⟩ else 1

theorem lift_mem (v : V) (k : K) (h : k ∈ stabilizer K v) :
    liftPoint v k = letter (.inl v) ⟨k,h⟩ := dif_pos h

theorem lift_mul (v : V) {g k : K} (hg : g ∈ stabilizer K v) (hk : k ∈ stabilizer K v) :
    liftPoint v (g*k) = liftPoint v g * liftPoint v k := by
  rw [lift_mem _ _ ((stabilizer K v).mul_mem hg hk),lift_mem _ _ hg,lift_mem _ _ hk]
  exact map_mul (letter (.inl v)) ⟨g,hg⟩ ⟨k,hk⟩

def take (V : Type) [MulAction K V] (k : K) : D K V :=
  letter (.inr k) ⟨k,Subgroup.mem_zpowers k⟩

theorem proj_take (k : K) : proj (factors K V) (take V k) = k :=
  proj_of _ _ _

theorem onto : Function.Surjective (proj (factors K V)) :=
  fun k => ⟨_,proj_take k⟩

variable (s : OrbitSection K V)
def delta (g : K) (v : V) := liftPoint (s.base v) (s.delta g v)

theorem proj_delta (g : K) (v : V) : proj (factors K V) (delta s g v) = s.delta g v := by
  rw [delta,lift_mem _ _ (s.delta_mem g v)]
  exact proj_of _ _ _

theorem delta_mul (g k : K) (v : V) :
    delta s (g*k) v = delta s g (k • v) * delta s k v := by
  unfold delta
  have hh := s.delta_mem g (k • v)
  rw [s.base_smul] at hh
  rw [s.base_smul,s.delta_mul,lift_mul _ hh (s.delta_mem k v)]

def liftAction : Almost.ActionLift (proj (factors K V)) V where
  val g v := take V (s.move (g • v)) * delta s g v * (take V (s.move v))⁻¹
  proj g v := by
    rw [map_mul,map_mul,map_inv,proj_delta,proj_take,proj_take]
    simp [OrbitSection.delta,mul_assoc]
  mul g k v := by
    rw [delta_mul,mul_smul]
    simp [mul_assoc]

end Parafree.Adic.Star

end
