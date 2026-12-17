module

public import Parafree.LayerOrder
import Lean.Elab.Tactic.Omega

/-!
# Integer characters on the chosen open subgroup
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

variable {m : ℕ} {a b g t : G} {s : Bool}

/-- Only the restriction to Hₘ is used. -/
structure Weight (T : Tower G) (m : ℕ) where
  val : G → ℤ
  mul : ∀ a ∈ T.H m, ∀ b ∈ T.H m, val (a*b) = val a + val b
  ker : ∀ g ∈ T.N m, val g = 0

namespace Weight

variable (W : Weight T m)

@[simp] theorem one : W.val 1 = 0 := W.ker 1 (T.N _).one_mem

theorem inv (hg : g ∈ T.H m) : W.val g⁻¹ = -W.val g := by
  have he := W.mul _ ((T.H m).inv_mem hg) _ hg
  rw [inv_mul_cancel,W.one] at he
  exact eq_neg_of_add_eq_zero_left he.symm

theorem diff (ha : a ∈ T.H m) (hb : b ∈ T.H m) :
    W.val (a*b⁻¹) = W.val a - W.val b := by
  rw [W.mul _ ha _ ((T.H _).inv_mem hb),W.inv hb,sub_eq_add_neg]

theorem same (ha : a ∈ T.H m) (hb : b ∈ T.H m) (he : a*b⁻¹ ∈ T.N m) :
    W.val a = W.val b := by
  apply sub_eq_zero.mp
  rw [← W.diff ha hb,W.ker _ he]

def char : T.H m →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (W.val g.val)
  map_one' := by change Multiplicative.ofAdd (W.val 1) = _;rw [W.one];rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (W.val (x.val*y.val)) = _
    rw [W.mul _ x.property _ y.property];rfl

theorem zpow (hg : g ∈ T.H m) (n : ℤ) : W.val (g^n) = n*W.val g := by
  have he := congrArg Multiplicative.toAdd (map_zpow W.char (⟨g,hg⟩ : T.H m) n)
  rw [toAdd_zpow,zsmul_eq_mul] at he
  exact he

def Onto : Prop := ∃ g ∈ T.H m, W.val g = 1

theorem surjective (ho : W.Onto) : Function.Surjective W.char := by
  obtain ⟨g,hg,he⟩ := ho
  intro n
  refine ⟨⟨_,(T.H m).zpow_mem hg n.toAdd⟩,?_⟩
  apply Multiplicative.toAdd.injective
  change W.val (g ^ n.toAdd) = n.toAdd
  rw [W.zpow hg,he,mul_one]

def kernel : Subgroup G where
  carrier := {g | g ∈ T.H m ∧ W.val g = 0}
  one_mem' := ⟨(T.H m).one_mem,W.one⟩
  mul_mem' := fun ha hb => ⟨(T.H m).mul_mem ha.1 hb.1,by
    rw [W.mul _ ha.1 _ hb.1,ha.2,hb.2,add_zero]⟩
  inv_mem' := fun hg => ⟨(T.H m).inv_mem hg.1,by rw [W.inv hg.1,hg.2,neg_zero]⟩

theorem kernel_le : W.kernel ≤ T.H m := fun _ h => h.1

theorem le_kernel : T.N m ≤ W.kernel := fun _ h => ⟨T.le _ h,W.ker _ h⟩

def nil (T : Tower G) (m : ℕ) : Weight T m :=
  ⟨fun _ => 0,fun _ _ _ _ => (add_zero 0).symm,fun _ _ => rfl⟩

def coordinate (T : Tower G) {i : ℕ} (hi : i < m) (k : ℕ) : Weight T m where
  val g := T.deg i g k
  mul a ha b hb := by rw [T.product _ _ (T.desc hi.le ha) _ (T.desc hi.le hb),Pi.add_apply]
  ker g hg := by
    rw [(T.ker _ _ (T.desc hi.le (T.le _ hg))).mpr (T.antitone hi hg)]
    rfl

def combine (W V : Weight T m) (c : ℤ) : Weight T m where
  val g := W.val g + c * V.val g
  mul a ha b hb := by
    rw [W.mul _ ha _ hb,V.mul _ ha _ hb,mul_add,add_add_add_comm]
  ker g hg := by rw [W.ker _ hg,V.ker _ hg,mul_zero,add_zero]

end Weight

end Parafree.Fractions
