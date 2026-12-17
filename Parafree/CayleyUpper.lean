module

public import Parafree.CayleyStokes
import Lean.Elab.Tactic.Omega

/-!
# A pair of one-Lipschitz integer functions
-/

@[expose] public section

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

def level (l v : G) : ℤ := C.dist l v
def tent (p : G) (D : ℕ) (v : G) : ℤ := ↑(D - C.dist p v)

theorem lip_level (l : G) : C.Lip (C.level l) := by
  intro x y
  have := C.tri l x y
  have hh := C.tri l y x
  rw [C.symm y x] at hh
  unfold level
  rw [abs_le]
  constructor <;> omega

theorem lip_tent (p : G) (D : ℕ) : C.Lip (C.tent p D) := by
  intro x y
  have := C.tri p x y
  have hh := C.tri p y x
  rw [C.symm y x] at hh
  unfold tent
  rw [abs_le]
  constructor <;> omega

theorem tent_nonneg (p : G) (D : ℕ) (x : G) : 0 ≤ C.tent p D x := by
  unfold tent
  omega

@[simp] theorem tent_peak (p : G) (D : ℕ) : C.tent p D p = D := by simp [tent]

theorem tent_zero (h : D ≤ C.dist p x) : C.tent p D x = 0 := by
  rw [tent,Nat.sub_eq_zero_of_le h,Nat.cast_zero]

theorem Path.write_zero {C : Cayley G α} {f : G → ℤ} (h : C.Path x y S n) (g : G → ℤ)
    (hf : ∀ z ∈ S, f z = 0) : ∃ w, Spells w n ∧ x*C.eval w = y ∧ C.integral f g x w = 0 := by
  induction h with
  | nil x => exact ⟨1,.nil,by simp,by simp⟩
  | @cons a b c S n he h ih =>
    obtain ⟨u,hu,hu',hv⟩ := ih (fun z hz => hf z (Or.inr hz))
    obtain ⟨i,hi⟩ := he
    refine ⟨_,.cons i hu,?_,?_⟩
    · rw [map_mul,← mul_assoc,hi,hu']
    rw [C.integral_mul,C.integral_letter,hi,hv,form,hf a (Or.inl rfl),hf b (Or.inr h.src)]
    simp

theorem word (x y : G) : ∃ w, Spells w (C.dist x y) ∧ x*C.eval w = y := by
  obtain ⟨w,hw,he,_⟩ := (C.shortest x y).choose_spec.write_zero (f := fun _ => 0)
    (fun _ => 0) (fun _ _ => rfl)
  exact ⟨w,hw,he⟩

end Parafree.Dehn.Cayley

end

/-!
## A telescoping lower bound on geodesics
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

theorem form_rise (hf : C.Lip f) (hn : ∀ a, 0 ≤ f a) (he : C.edge x y)
    (hg : g y = g x + 1) :
    0 ≤ form f g x y ∧ f y * f y ≤ f x * f x + form f g x y := by
  have hh := abs_le.mp (hf y x)
  have := C.hop_rev he
  have h₁ : 0 ≤ f x + f y := add_nonneg (hn _) (hn _)
  have h₂ : f y - f x ≤ 1 := by omega
  rw [form,hg,add_sub_cancel_left,mul_one]
  refine ⟨h₁,?_⟩
  have h₃ := mul_le_mul_of_nonneg_left h₂ h₁
  rw [mul_one] at h₃
  have h₄ : (f x + f y) * (f y - f x) = f y * f y - f x * f x := by ring
  omega

theorem integral_rise (hf : C.Lip f) (hn : ∀ a, 0 ≤ f a) (hg : C.Lip g)
    (hw : Spells w n) (he : g (x*C.eval w) = g x + n) :
    0 ≤ C.integral f g x w ∧
      f (x*C.eval w) * f (x*C.eval w) ≤ f x * f x + C.integral f g x w := by
  induction hw generalizing x with
  | nil => simp
  | @cons i w n hw ih =>
    let y := x*C.eval (letter i)
    have h₁ : C.edge x y := ⟨i,rfl⟩
    rw [map_mul,← mul_assoc,Nat.cast_add,Nat.cast_one] at he
    change g (y*C.eval w) = g x + ((n : ℤ)+1) at he
    have := abs_le.mp (hg y x)
    have := C.hop_rev h₁
    have := abs_le.mp (hg (y*C.eval w) y)
    have hb := (C.spelled y hw).choose_spec.le
    rw [C.symm] at hb
    have h₂ := form_rise hf hn h₁ (show g y = g x + 1 by omega)
    have h₃ := ih (x := y) (by omega)
    rw [C.integral_mul,C.integral_letter,map_mul,← mul_assoc x]
    change 0 ≤ form f g x y + C.integral f g y w ∧
      f (y*C.eval w) * f (y*C.eval w) ≤ f x * f x + (form f g x y + C.integral f g y w)
    constructor <;> omega

end Parafree.Dehn.Cayley

end

/-!
## The triangular weight detects a long straight arc
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

theorem central_word (he : C.dist l r = C.dist l p + C.dist p r) (hl : D ≤ C.dist p l) :
    ∃ w, Spells w (C.dist l r) ∧ l*C.eval w = r ∧
      (D : ℤ)*D ≤ C.integral (C.tent p D) (C.level l) l w := by
  obtain ⟨u,hu,hu'⟩ := C.word l p
  obtain ⟨v,hv,hv'⟩ := C.word p r
  have hh := integral_rise (C.lip_tent p D) (C.tent_nonneg p D) (C.lip_level l)
    hu (x := l) (by rw [hu'];simp [level])
  have hi := integral_rise (C.lip_tent p D) (C.tent_nonneg p D) (C.lip_level l)
    hv (x := p) (by rw [hv'];simp [level,he])
  rw [hu',C.tent_peak,C.tent_zero hl,zero_mul,zero_add] at hh
  refine ⟨u*v,he.symm ▸ hu.mul hv,?_,?_⟩
  · rw [map_mul,← mul_assoc,hu',hv']
  rw [C.integral_mul,hu']
  exact hh.2.trans (le_add_of_nonneg_right hi.1)

theorem detour_word {C : Cayley G α} (hb : C.Bypass p D l r n) :
    ∃ w m, Spells w m ∧ m ≤ n ∧ l*C.eval w = r ∧
      C.integral (C.tent p D) (C.level l) l w = 0 := by
  obtain ⟨S,m,hs,hm,ho⟩ := hb
  obtain ⟨w,hw,he,hg⟩ := hs.write_zero (f := C.tent p D) (C.level l)
    (fun z hz => C.tent_zero (ho z hz))
  exact ⟨w,m,hw,hm,he,hg⟩

end Parafree.Dehn.Cayley

end

/-!
## Bounding the radius of a geodesic detour
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

variable {C}

theorem LinearArea.detours (ha : C.LinearArea k) : C.DetourBound (34*k) := by
  intro p D l r hD he hl hl' _ hr hb
  obtain ⟨w,hw,hw',h₁⟩ := C.central_word he hl
  obtain ⟨v,m,hv,hm,hv',h₂⟩ := detour_word hb
  have hh := ha.compare (C.lip_tent p D) (C.lip_level l) hw hv
    (mul_left_cancel (hw'.trans hv'.symm)) l
  rw [h₂,sub_zero] at hh
  have h₃ : ((D*D : ℕ) : ℤ) ≤ ((k*(C.dist l r + m) : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact h₁.trans ((le_abs_self _).trans hh)
  have h₄ : D*D ≤ k*(C.dist l r + m) := Nat.cast_le.mp h₃
  have h₅ : C.dist l r + m ≤ 34*D := by
    rw [C.symm l p] at he
    omega
  have h₆ := h₄.trans (Nat.mul_le_mul_left k h₅)
  rw [← Nat.mul_assoc,Nat.mul_comm k 34] at h₆
  exact Nat.le_of_mul_le_mul_right h₆ hD

theorem thin_of_presentation (P : Presentation G α) : ∃ k, P.cayley.ThinTriangles k := by
  obtain ⟨k,hk⟩ := linear_area P
  exact ⟨_,hk.detours.thin⟩

end Parafree.Dehn.Cayley

end
