module

public import Parafree.Characters
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Abelianization modulo p
-/

@[expose] public section

namespace Parafree

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {p : ℕ}

def multiples (A : Type u) [AddCommGroup A] (p : ℕ) : AddSubgroup A where
  carrier := {x | ∃ y : A, p • y = x}
  zero_mem' := ⟨0, smul_zero p⟩
  add_mem' := by
    rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, smul_add _ _ _⟩
  neg_mem' := by
    rintro a ⟨x, rfl⟩
    exact ⟨-x, smul_neg _ _⟩

abbrev ModAb (G : Type u) [Group G] (p : ℕ) := Ab G ⧸ multiples (Ab G) p

instance modAbModule (G : Type u) [Group G] (p : ℕ) : Module (ZMod p) (ModAb G p) :=
  QuotientAddGroup.zmodModule (fun x => ⟨x, rfl⟩)

def modAb (p : ℕ) (g : G) : ModAb G p := QuotientAddGroup.mk' _ (ab g)

theorem modAb_surjective (p : ℕ) : Function.Surjective (modAb p : G → ModAb G p) :=
  (QuotientAddGroup.mk'_surjective _).comp ab_surjective

@[simp] theorem modAb_one : modAb p (1 : G) = 0 := by rw [modAb, ab_one, map_zero]

@[simp] theorem modAb_mul (x y : G) : modAb p (x * y) = modAb p x + modAb p y := by
  rw [modAb, ab_mul, map_add]; rfl

theorem modAb_eq_zero (x : G) : modAb p x = 0 ↔ ∃ a : Ab G, p • a = ab x :=
  QuotientAddGroup.eq_zero_iff _

def modAbHom (p : ℕ) (G : Type u) [Group G] : G →* Multiplicative (ModAb G p) where
  toFun g := Multiplicative.ofAdd (modAb p g)
  map_one' := congrArg Multiplicative.ofAdd modAb_one
  map_mul' x y := congrArg Multiplicative.ofAdd (modAb_mul x y)

variable {A : Type v} [AddCommGroup A] [Module (ZMod p) A]

noncomputable def modAbLift (p : ℕ) {A : Type v} [AddCommGroup A] [Module (ZMod p) A]
    (f : G →* Multiplicative A) : ModAb G p →ₗ[ZMod p] A :=
  (QuotientAddGroup.lift (multiples (Ab G) p) (abHomEquiv _ _ f) (by
    rintro _ ⟨x, rfl⟩
    rw [AddMonoidHom.mem_ker, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
      ZMod.natCast_self, zero_smul])).toZModLinearMap p

@[simp] theorem modAbLift_apply (f : G →* Multiplicative A) (x : G) :
    modAbLift p f (modAb p x) = (f x).toAdd := abHomEquiv_apply _ _

noncomputable def modAbEquiv (G : Type u) [Group G] (p : ℕ)
    (A : Type v) [AddCommGroup A] [Module (ZMod p) A] :
    (G →* Multiplicative A) ≃ (ModAb G p →ₗ[ZMod p] A) where
  toFun := modAbLift p
  invFun l := (AddMonoidHom.toMultiplicative l.toAddMonoidHom).comp (modAbHom p G)
  left_inv f := by
    apply MonoidHom.ext
    intro x
    exact congrArg Multiplicative.ofAdd (modAbLift_apply (p := p) f x)
  right_inv l := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := modAb_surjective p x
    rw [modAbLift_apply]
    rfl

noncomputable def modAbMap (p : ℕ) (f : G →* Q) : ModAb G p →ₗ[ZMod p] ModAb Q p :=
  modAbLift p ((modAbHom p Q).comp f)

@[simp] theorem modAbMap_apply (f : G →* Q) (g : G) :
    modAbMap p f (modAb p g) = modAb p (f g) := modAbLift_apply _ _

noncomputable def conjMod (H : Subgroup G) [H.Normal] (p : ℕ) :
    G →* Module.End (ZMod p) (ModAb H p) where
  toFun g := modAbMap p (MulAut.conjNormal (H := H) g).toMonoidHom
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := modAb_surjective p x
    rw [modAbMap_apply, map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := modAb_surjective p x
    rw [Module.End.mul_apply, modAbMap_apply, modAbMap_apply, modAbMap_apply, map_mul]
    rfl

@[simp] theorem conjMod_apply (H : Subgroup G) [H.Normal] (g : G) (x : H) :
    conjMod H p g (modAb p x) = modAb p (MulAut.conjNormal g x) :=
  modAbMap_apply _ _

end Parafree
