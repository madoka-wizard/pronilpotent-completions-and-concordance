module

public import Parafree.HmlDetection
public import Parafree.HmlGeneration
import Lean.Elab.Tactic.Omega

/-!
# Endomorphisms given by substitutions in the free completion
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Revised.Branches

open Family Lamp Surface
open scoped commutatorElement

variable {k α : Type} [Field k]

/-- Extension, also for a target with arbitrarily many free generators. -/
theorem substitute {G H : Type} [Group G] [Group H] (f : G →* Completion H) :
    ∃ F : Completion G →* Completion H, ∀ g, F (unit G g) = f g := by
  let d (n : ℕ) := (proj H n).comp f
  let v (n : ℕ) := (QuotientGroup.lift (lowerCentral G n) (d n)
    (lowerCentral_le_ker _ (nil_stage H n))).comp (proj G n)
  have hc : ∀ i j (h : i ≤ j) x, down H h (v j x) = v i x := by
    intro i j h x
    obtain ⟨a,ha⟩ := approx x j
    have hu (k : ℕ) (hk : k ≤ j) : v k x = proj H k (f a) := by
      rw [show v k x = _ from MonoidHom.comp_apply _ (proj G k) x,ha k hk]
      rfl
    rw [hu j le_rfl,hu i h,down_proj]
  obtain ⟨F,hF,_⟩ := universal v hc
  refine ⟨F,fun g => coord_ext fun i => ?_⟩
  rw [hF]
  rfl

theorem two_substitute (a b : P α) :
    ∃ F : P Bool →* P α, F (letter false) = a ∧ F (letter true) = b := by
  let u := fun x : Bool => if x then b else a
  obtain ⟨F,h⟩ := substitute (FreeGroup.lift u)
  exact ⟨F,(h (letters false)).trans (show FreeGroup.lift u (letters false) = u false from FreeGroup.lift_apply_of),
    (h (letters true)).trans (show FreeGroup.lift u (letters true) = u true from FreeGroup.lift_apply_of)⟩

theorem additive_zero {A : Type} [AddGroup A] (p : P Bool → A)
    (h : ∀ x y, p (x*y) = p x + p y) (hc : ∀ i, p (letter i) = 0) : ∀ x, p x = 0 := by
  let q : P Bool →* Multiplicative A :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (p x))
      (fun x y => congrArg Multiplicative.ofAdd (h x y))
  have he : q.comp (unit Two) = 1 := by
    apply FreeGroup.ext_hom
    intro i
    exact congrArg Multiplicative.ofAdd (hc i)
  intro x
  exact congrArg Multiplicative.toAdd (generated q (fun a => DFunLike.congr_fun he a) x)

/-- A formal series valued crossed homomorphism on the rank two completion
is determined by its two values once the character is fixed. Each extra
coordinate of the difference is an additive character. -/
theorem crossed_zero (p : P Bool → Lamp.Seq k) (height : P Bool → ℤ)
    (h : ∀ x y, p (x*y) = p x + (shift k ^ height x) (p y))
    (hc : ∀ i, p (letter i) = 0) (x : P Bool) : p x = 0 := by
  funext n
  change p x n = 0
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    refine additive_zero (fun y => p y n) ?_ (fun i => congrFun (hc i) n) x
    intro u v
    rw [h,Pi.add_apply,initial (x := p v) (n := n) (fun j hj => ih j hj v) _ _ le_rfl]

theorem height_fixed (C : Chart k (P Bool)) (T : P Bool →* P Bool)
    (h : ∀ i, C.ht (T (letter i)) = C.ht (letter i)) (x : P Bool) :
    C.ht (T x) = C.ht x := by
  apply sub_eq_zero.mp
  refine additive_zero (fun y => C.ht (T y) - C.ht y) ?_ (fun i => sub_eq_zero.mpr (h i)) x
  intro u v
  rw [map_mul,C.degree,C.degree]
  abel

theorem commute_action (k : Type) [Field k] (i j : ℤ) (x : Lamp.Seq k) :
    (shift k ^ i) ((shift k ^ j) x) = (shift k ^ j) ((shift k ^ i) x) := by
  rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← zpow_add,← zpow_add,add_comm]

theorem series_transform (C : Chart k (P Bool)) (T : P Bool →* P Bool) (z : ℤ)
    (ht : ∀ i, C.ht (T (letter i)) = C.ht (letter i))
    (hc : ∀ i, C.tr (T (letter i)) = (shift k ^ z) (C.tr (letter i)) - C.tr (letter i))
    (x : P Bool) : C.tr (T x) = (shift k ^ z) (C.tr x) - C.tr x := by
  apply sub_eq_zero.mp
  refine crossed_zero (fun y => C.tr (T y) - ((shift k ^ z) (C.tr y) - C.tr y))
    C.ht ?_ (fun i => sub_eq_zero.mpr (hc i)) x
  intro u v
  rw [map_mul,C.product,C.product,height_fixed C T ht,map_add,commute_action k z (C.ht u),
    map_sub,map_sub]
  abel

end Parafree.Pro.Homology.Revised.Branches
