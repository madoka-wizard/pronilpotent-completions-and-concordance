module

public import Parafree.RegionStep
import Lean.Elab.Tactic.Omega

/-!
# Paths carrying compatible group labels in the configuration regions
-/

@[expose] public section

namespace Parafree.Almost.World

universe u v w z

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {I : Type w} [MulAction G I] {Z : Type z}

variable (W : World G V I Z) {H L : Subgroup G} {x y : V} {i : I}

variable {K : Type u} [Group K] (q : K →* G) {a b c : K}


structure Labels (H : Subgroup G) (F : Type*) [Group F] where
  val : K → V → V → F
  comp : ∀ a x y z, x ∈ W.region q H a → y ∈ W.region q H a → z ∈ W.region q H a →
    val a x y * val a y z = val a x z
  same : ∀ a b x y, (q a)⁻¹ * q b ∈ H → x ∈ W.region q H a → y ∈ W.region q H a →
    val a x y = val b x y

namespace Labels

variable {W q} {F : Type*} [Group F] (D : W.Labels q H F)

theorem refl (a : K) (x : V) (hx : x ∈ W.region q H a) : D.val a x x = 1 :=
  mul_right_cancel ((D.comp a _ _ _ hx hx hx).trans (one_mul _).symm)

theorem inv (a : K) (x y : V) (hx : x ∈ W.region q H a) (hy : y ∈ W.region q H a) :
    D.val a y x = (D.val a x y)⁻¹ :=
  eq_inv_of_mul_eq_one_left ((D.comp _ _ _ _ hy hx hy).trans (D.refl _ _ hy))

inductive Route : ℕ → V → V → F → Prop
  | nil (x : V) : Route 0 x x 1
  | step {n x y z f} (a : K) (hx : x ∈ W.region q H a) (hy : y ∈ W.region q H a)
      (rest : Route n y z f) : Route (n+1) x z (D.val a x y * f)

variable {D} {z : V} {n m : ℕ} {u v : F}

theorem Route.one (D : W.Labels q H F) (a : K) (hx : x ∈ W.region q H a)
    (hy : y ∈ W.region q H a) : D.Route 1 x y (D.val a x y) := by
  simpa only [mul_one] using Route.step (D := D) a hx hy (Route.nil y)

theorem Route.trans (h : D.Route n x y u) (k : D.Route m y z v) :
    D.Route (m+n) x z (u*v) := by
  induction h with
  | nil => simpa
  | step a hx hy _ ih =>
    rw [← Nat.add_assoc,mul_assoc]
    exact .step a hx hy (ih k)

theorem Route.reverse (h : D.Route n x y u) : D.Route n y x u⁻¹ := by
  induction h with
  | nil x => rw [inv_one]; exact .nil _
  | @step n x y z f a hx hy _ ih =>
    rw [mul_inv_rev,← D.inv a x y hx hy, Nat.add_comm]
    exact ih.trans (Route.one D a hy hx)

theorem route_exists (D : W.Labels q H F) (R : W.Arranged q H)
    (hx : W.Fits q H x) (hy : W.Fits q H y) : ∃ n u, D.Route n x y u := by
  generalize he : (W.changes x y).ncard = m
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    rcases eq_or_ne x y with rfl | hn
    · exact ⟨_,_,Route.nil _⟩
    obtain ⟨a,z,hax,haz,hl⟩ := R.advance hx hy hn
    obtain ⟨n,u,hr⟩ := ih _ (hl.trans_eq he) (R.region_fits haz) rfl
    exact ⟨_,_,Route.step a hax haz hr⟩

theorem Route.split (R : W.Arranged q H) (a : K) (h : D.Route n x y u) :
    (∀ i ∈ W.block q H a, W.atCoord x i = W.atCoord y i) ∨
    ∃ (l r : ℕ) (s t : V) (p d : F), l+r+1 = n ∧ D.Route l x s p ∧
      (∀ i ∈ W.block q H a, W.atCoord x i = W.atCoord s i) ∧
      s ∈ W.region q H a ∧ t ∈ W.region q H a ∧ D.Route r t y d ∧
      u = p * (D.val a s t * d) := by
  induction h with
  | nil => exact Or.inl fun _ _ => rfl
  | @step n x y z f b hx hy hr ih =>
    by_cases he : (q b)⁻¹ * q a ∈ H
    · right
      have ex : x ∈ W.region q H a := W.region_same q he ▸ hx
      have ey : y ∈ W.region q H a := W.region_same q he ▸ hy
      exact ⟨0,n,x,y,1,f,by omega,.nil _,fun _ _ => rfl,ex,ey,hr,
        by rw [one_mul,D.same b a _ _ he hx hy]⟩
    have eq (i : I) (hi : i ∈ W.block q H a) : W.atCoord x i = W.atCoord y i := by
      have hn : i ∉ W.block q H b := fun h => he (R.meet h hi)
      exact (hx i hn).trans (hy i hn).symm
    rcases ih with h | ⟨l,r,s,t,p,d,hl,hp,heq,hs,ht,hd,rfl⟩
    · exact Or.inl fun i hi => (eq i hi).trans (h i hi)
    exact Or.inr ⟨l+1,r,s,t,_,d,by omega,.step b hx hy hp,
      fun i hi => (eq i hi).trans (heq i hi),hs,ht,hd,(mul_assoc _ _ _).symm⟩

end Labels

end Parafree.Almost.World
