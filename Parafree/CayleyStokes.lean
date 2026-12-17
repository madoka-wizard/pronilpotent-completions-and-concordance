module

public import Parafree.CayleyBound
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Max
import Lean.Elab.Tactic.Omega

/-!
# Integral of an antisymmetric edge weight along a word
-/

@[expose] public section

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

variable (f g : G → ℤ)

def form (a b : G) : ℤ := (f a + f b) * (g b - g a)

omit [Group G] in
theorem form_swap (a b : G) : form f g b a = -form f g a b := by
  unfold form
  ring

def liftForm : FreeGroup α →* Multiplicative ℤ ≀ᵣ G :=
  FreeGroup.lift fun i =>
    ⟨fun z => Multiplicative.ofAdd (form f g z⁻¹ (z⁻¹*C.eval (FreeGroup.of i))),
      C.eval (FreeGroup.of i)⟩

theorem form_state (w : FreeGroup α) : (C.liftForm f g w).right = C.eval w := by
  have he : RegularWreathProduct.rightHom.comp (C.liftForm f g) = C.eval := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,liftForm,FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun he w

def integral (x : G) (w : FreeGroup α) : ℤ :=
  Multiplicative.toAdd ((C.liftForm f g w).left x⁻¹)

@[simp] theorem integral_one (x : G) : C.integral f g x 1 = 0 := by
  rw [integral,map_one];rfl

theorem integral_mul (x : G) (w v : FreeGroup α) :
    C.integral f g x (w*v) =
      C.integral f g x w + C.integral f g (x*C.eval w) v := by
  unfold integral
  rw [map_mul,RegularWreathProduct.mul_left,Pi.mul_apply,mul_inv_rev,C.form_state]
  rfl

theorem integral_inv (x : G) (w : FreeGroup α) :
    C.integral f g (x*C.eval w) w⁻¹ = -C.integral f g x w := by
  have hh := C.integral_mul f g x w w⁻¹
  rw [mul_inv_cancel,C.integral_one] at hh
  omega

theorem integral_of (x : G) (i : α) : C.integral f g x (FreeGroup.of i) =
    form f g x (x*C.eval (FreeGroup.of i)) := by
  rw [integral,liftForm,FreeGroup.lift_apply_of]
  change form f g (x⁻¹)⁻¹ ((x⁻¹)⁻¹*C.eval (FreeGroup.of i)) = _
  rw [inv_inv]

theorem integral_letter (x : G) (i : α × Bool) :
    C.integral f g x (letter i) = form f g x (x*C.eval (letter i)) := by
  rcases i with ⟨i,t⟩
  cases t
  · have hh := C.integral_inv f g (x*(C.eval (FreeGroup.of i))⁻¹) (FreeGroup.of i)
    rw [inv_mul_cancel_right,C.integral_of,inv_mul_cancel_right,← form_swap] at hh
    change C.integral f g x (FreeGroup.of i)⁻¹ = form f g x (x*C.eval (FreeGroup.of i)⁻¹)
    rwa [map_inv]
  exact C.integral_of f g x i

end Parafree.Dehn.Cayley

end

/-!
## Subtracting a constant and bounding the error along a path
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

variable (f g : G → ℤ)

def Lip : Prop := ∀ a b, |f a - f b| ≤ (C.dist a b : ℤ)

def centered (a x : G) (w : FreeGroup α) :=
  C.integral f g x w - 2*f a*(g (x*C.eval w) - g x)

@[simp] theorem centered_one (a x : G) : C.centered f g a x 1 = 0 := by
  simp [centered]

theorem centered_mul (a x : G) (w v : FreeGroup α) :
    C.centered f g a x (w*v) =
      C.centered f g a x w + C.centered f g a (x*C.eval w) v := by
  unfold centered
  rw [C.integral_mul,map_mul,← mul_assoc x]
  ring

theorem centered_letter (a x : G) (i : α × Bool) :
    C.centered f g a x (letter i) =
      (f x - f a + (f (x * C.eval (letter i)) - f a)) *
        (g (x * C.eval (letter i)) - g x) := by
  rw [centered,C.integral_letter,form]
  ring

variable {C f g}

theorem lip_step (hf : C.Lip f) (hg : C.Lip g) (he : C.edge x y)
    (hx : C.dist a x ≤ k) (hy : C.dist a y ≤ k) :
    |(f x - f a + (f y - f a)) * (g y - g x)| ≤ 2*(k : ℤ) := by
  have h₁ := hf x a
  have h₂ := hf y a
  have h₃ := hg y x
  have h₄ := C.hop_rev he
  rw [C.symm] at h₁ h₂
  rw [abs_mul]
  have h₅ := abs_add_le (f x - f a) (f y - f a)
  have he' : |g y - g x| ≤ 1 := by omega
  exact (mul_le_mul_of_nonneg_left he' (abs_nonneg _)).trans (by rw [mul_one];omega)

end Parafree.Dehn.Cayley

end

/-!
## Area bounds uniform in the starting vertex
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

variable (f g : G → ℤ)

variable {C f g}

theorem centered_bound (hf : C.Lip f) (hg : C.Lip g)
    (hw : Spells w n) (hx : C.dist a x + n ≤ k) :
    |C.centered f g a x w| ≤ (2*(k : ℤ))*n := by
  induction hw generalizing x with
  | nil => simp
  | @cons e w n hw ih =>
    let y := x*C.eval (letter e)
    have he : C.edge x y := ⟨e,rfl⟩
    have := C.hop he
    have := C.tri a x y
    have hh := ih (x := y) (by omega)
    rw [C.centered_mul,C.centered_letter]
    have hl := lip_step hf hg he (show C.dist a x ≤ k by omega)
      (show C.dist a y ≤ k by omega)
    apply (abs_add_le _ _).trans
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm ((2*(k : ℤ))*n)]
    exact add_le_add hl hh

theorem closed_bound (hf : C.Lip f) (hg : C.Lip g)
    (hw : Spells w n) (he : C.eval w = 1) (x : G) :
    |C.integral f g x w| ≤ ((2*n*n : ℕ) : ℤ) := by
  have hh := centered_bound hf hg hw (a := x) (x := x) (k := n) (by simp)
  simpa only [centered,he,mul_one,sub_self,mul_zero,sub_zero,Nat.cast_mul,Nat.cast_ofNat] using hh

variable (P : Presentation G α)

theorem relator_bound : ∃ k : ℕ, ∀ f g : G → ℤ, P.cayley.Lip f → P.cayley.Lip g →
    ∀ w ∈ P.rels, ∀ x, |P.cayley.integral f g x w| ≤ (k : ℤ) := by
  let _ := P.finite.to_subtype
  let _ := Fintype.ofFinite ↥P.rels
  choose len hlen using (fun w : P.rels => exists_spelling w.val)
  let size := fun w => 2 * len w * len w
  refine ⟨Finset.univ.sup size,?_⟩
  intro f g hf hg w hw x
  let u : P.rels := ⟨w,hw⟩
  have he : P.cayley.eval w = 1 := MonoidHom.mem_ker.mp (P.valid hw)
  exact (closed_bound hf hg (hlen u) he x).trans
    (Nat.cast_le.mpr (Finset.le_sup (f := size) (Finset.mem_univ u)))

end Parafree.Dehn.Cayley

end

/-!
## The integral over the boundary is controlled by the number of cells
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

variable (f g : G → ℤ)

theorem loop_inv (x : G) (hw : C.eval w = 1) :
    C.integral f g x w⁻¹ = -C.integral f g x w := by
  simpa only [hw,mul_one] using C.integral_inv f g x w

theorem loop_conj (x : G) (hw : C.eval w = 1) (v : FreeGroup α) :
    C.integral f g x (v*w*v⁻¹) = C.integral f g (x*C.eval v) w := by
  rw [C.integral_mul,C.integral_mul,map_mul,hw,mul_one,C.integral_inv]
  omega

variable {C f g} {R : Set (FreeGroup α)}

theorem cellular (hr : R ⊆ (C.eval.ker : Set (FreeGroup α)))
    (hk : ∀ w ∈ R, ∀ x, |C.integral f g x w| ≤ (k : ℤ))
    (hw : Fills R w n) (x : G) :
    |C.integral f g x w| ≤ ((k*n : ℕ) : ℤ) := by
  have he : ∀ {w n}, Fills R w n → C.eval w = 1 :=
    fun h => MonoidHom.mem_ker.mp (Subgroup.normalClosure_le_normal hr h.mem)
  induction hw generalizing x with
  | empty => simp
  | cell h =>
    rw [mul_one]
    exact hk _ h x
  | inv h ih =>
    rw [C.loop_inv f g x (he h),abs_neg]
    exact ih x
  | conj v h ih =>
    rw [C.loop_conj f g x (he h)]
    exact ih _
  | mul h₁ h₂ ih₁ ih₂ =>
    rw [C.integral_mul,Nat.mul_add,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (ih₁ _) (ih₂ _))
  | weaken _ hn ih =>
    exact (ih x).trans (Nat.cast_le.mpr (Nat.mul_le_mul_left k hn))

end Parafree.Dehn.Cayley

end

/-!
## A uniform bound on the integral around loops
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

variable (f g : G → ℤ)

def LinearArea (k : ℕ) : Prop :=
  ∀ f g : G → ℤ, C.Lip f → C.Lip g → ∀ w n, Spells w n → C.eval w = 1 →
    ∀ x, |C.integral f g x w| ≤ ((k*n : ℕ) : ℤ)

theorem linear_area (P : Presentation G α) : ∃ k, P.cayley.LinearArea k := by
  obtain ⟨k,hk⟩ := relator_bound P
  refine ⟨k*P.rate,?_⟩
  intro f g hf hg w n hw he x
  rw [Nat.mul_assoc]
  exact cellular (C := P.cayley) P.valid (hk f g hf hg) (P.linear w n hw he) x

theorem cancel_value (x : G) (w v : FreeGroup α) (he : C.eval w = C.eval v) :
    C.integral f g x (w*v⁻¹) = C.integral f g x w - C.integral f g x v := by
  rw [C.integral_mul,he,C.integral_inv,sub_eq_add_neg]

theorem spells_inv (h : Spells w n) : Spells w⁻¹ n := by
  induction h with
  | nil => rw [inv_one];exact .nil
  | @cons e w n h ih =>
    rw [mul_inv_rev]
    have he : (letter e)⁻¹ = letter (e.1,!e.2) := by
      rcases e with ⟨i,t⟩
      cases t <;> simp [letter]
    rw [he]
    exact ih.mul (.single _)

theorem LinearArea.compare {C : Cayley G α} {f g : G → ℤ} (ha : C.LinearArea k)
    (hf : C.Lip f) (hg : C.Lip g) (h₁ : Spells w n) (h₂ : Spells w' m)
    (he : C.eval w = C.eval w') (x : G) :
    |C.integral f g x w - C.integral f g x w'| ≤ ((k*(n+m) : ℕ) : ℤ) := by
  rw [← C.cancel_value _ _ _ _ _ he]
  exact ha f g hf hg _ _ (h₁.mul (spells_inv h₂)) (by rw [map_mul,map_inv,he,mul_inv_cancel]) x

end Parafree.Dehn.Cayley

end
