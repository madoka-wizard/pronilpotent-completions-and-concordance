module

public import Parafree.ActionLift
public import Parafree.RegionFlat
import Lean.Elab.Tactic.Omega

/-!
# Transport on translated regions from one specified section
-/

@[expose] public section

namespace Parafree.Almost

universe u v w z b
open MulAction

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {F : Type b} [Group F] {π : F →* G} {K : Type u} [Group K] {q : K →* G}

variable {I : Type w} [MulAction G I] {Z : Type z} {W : World G V I Z}
  {H : Subgroup G} {C : ActionLift π V}


structure Gauge (C : ActionLift π V) (q : K →* G) (ρ : K →* F) where
  val : V → F
  proj : ∀ v, π (val v) = 1
  change : ∀ k v, val (q k • v) * C.val (q k) v = ρ k * val v

namespace Gauge

variable {ρ : H →* F} (P : Gauge C H.subtype ρ) (W : World G V I Z) (q : K →* G)

def atRep (a : K) (x : V) := P.val ((q a)⁻¹ • x) * C.val (q a)⁻¹ x

theorem atRep_change {a b : K} (he : (q a)⁻¹ * q b ∈ H) (x : V) :
    P.atRep q a x = ρ ⟨_,he⟩ * P.atRep q b x := by
  let t : H := ⟨_,he⟩
  have e := P.change t ((q b)⁻¹ • x)
  change P.val (((q a)⁻¹ * q b) • _) * C.val ((q a)⁻¹ * q b) _ = _ at e
  rw [mul_smul,smul_inv_smul] at e
  unfold atRep
  rw [← mul_assoc,← e,mul_assoc,← C.mul,mul_inv_cancel_right]

theorem atRep_smul (g a : K) (x : V) :
    P.atRep q (g*a) (q g • x) = P.atRep q a x * (C.val (q g) x)⁻¹ := by
  apply eq_mul_inv_iff_mul_eq.mpr
  rw [atRep,atRep,mul_assoc,← C.mul,← mul_smul,map_mul,mul_inv_rev,inv_mul_cancel_right]

def labels : W.Labels q H F where
  val a x y := (P.atRep q a x)⁻¹ * P.atRep q a y
  comp _ _ _ _ _ _ _ := by simp [mul_assoc]
  same a b x y he _ _ := by
    rw [P.atRep_change q he x,P.atRep_change q he y]
    simp [mul_assoc]

theorem labels_proj (a : K) (x y : V) : π ((P.labels W q).val a x y) = 1 := by
  simp [labels,atRep,P.proj,C.proj]

theorem labels_move (g a : K) (x y : V) :
    (P.labels W q).val (g*a) (q g • x) (q g • y) =
      C.val (q g) x * (P.labels W q).val a x y * (C.val (q g) y)⁻¹ := by
  simp only [labels,P.atRep_smul,mul_inv_rev,inv_inv,mul_assoc]

theorem labels_one (x y : V) :
    (P.labels W q).val 1 x y = (P.val x)⁻¹ * P.val y := by
  simp [labels,atRep,C.one]

variable {W q} {n : ℕ} {u : F} {x y : V}

theorem route_proj (h : (P.labels W q).Route n x y u) : π u = 1 := by
  induction h with
  | nil => exact map_one _
  | step a hx hy h ih => rw [map_mul,P.labels_proj,ih,one_mul]

theorem route_move (h : (P.labels W q).Route n x y u) (g : K) :
    (P.labels W q).Route n (q g • x) (q g • y) (C.val (q g) x * u * (C.val (q g) y)⁻¹) := by
  induction h with
  | nil x => simp; exact .nil _
  | @step n x y z u a hx hy h ih =>
    have e := World.Labels.Route.step (g*a) (W.region_smul q hx g) (W.region_smul q hy g) ih
    simpa only [P.labels_move,mul_assoc,inv_mul_cancel_left] using e

end Gauge

end Parafree.Almost
