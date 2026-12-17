module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Tactic.Group
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The two presentations in Proposition 2.5
-/

noncomputable section

namespace Parafree.Baumslag

open Equiv

variable {G H : Type} [Group G] [Group H] {n : ℕ}

inductive Letter where
  | a | b | t

def defining (f : Letter → G) : G := f .a ^ 2 * f .b ^ 2 * (f .t ^ 3)⁻¹

def rels : Set (FreeGroup Letter) := {defining FreeGroup.of}

abbrev Q := PresentedGroup rels

def a : Q := PresentedGroup.of Letter.a
def b : Q := PresentedGroup.of Letter.b
def t : Q := PresentedGroup.of Letter.t

theorem relation : a^2 * b^2 = t^3 := by
  have he := PresentedGroup.one_of_mem (rels := rels)
    (x := defining FreeGroup.of) (Set.mem_singleton _)
  rw [defining,map_mul,map_mul,map_pow,map_pow,map_inv,map_pow] at he
  exact mul_inv_eq_one.mp he

def extend (f : Letter → G) (h : f .a^2 * f .b^2 = f .t^3) : Q →* G :=
  PresentedGroup.toGroup (f := f) (by
    rintro r (rfl : r = defining FreeGroup.of)
    simp only [defining,map_mul,map_pow,map_inv,FreeGroup.lift_apply_of,h,mul_inv_cancel])

@[simp] theorem extend_of (f : Letter → G) (h : f .a^2 * f .b^2 = f .t^3) (j : Letter) :
    extend f h (PresentedGroup.of j) = f j := PresentedGroup.toGroup.of _

/-- Two distinguished generators and n further handles give genus n+1. -/
inductive Handle (n : ℕ) where
  | s | w | x (i : Fin n) | z (i : Fin n)

def pair (x z : G) : G := x * z * x⁻¹ * z⁻¹

/-- Product of the first i commutators in reverse order, followed by w. -/
def file (f : Handle n → G) : ℕ → G
  | 0 => f .w
  | i+1 => if h : i < n then pair (f (.x ⟨i,h⟩)) (f (.z ⟨i,h⟩)) * file f i
    else file f i

@[simp] theorem file_zero (f : Handle n → G) : file f 0 = f .w := rfl

theorem file_step (f : Handle n → G) {i : ℕ} (h : i < n) :
    file f (i+1) = pair (f (.x ⟨i,h⟩)) (f (.z ⟨i,h⟩)) * file f i := by
  rw [file,dif_pos h]

theorem map_file (e : G →* H) (f : Handle n → G) {i : ℕ} (hi : i ≤ n) :
    e (file f i) = file (e ∘ f) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [file_step f hi,file_step _ hi,map_mul,ih (by omega)]
    simp only [pair,map_mul,map_inv,Function.comp_apply]

def surfaceRel (f : Handle n → G) : G := f .s * f .w * (f .s)⁻¹ * (file f n)⁻¹

def surfaceRels (n : ℕ) : Set (FreeGroup (Handle n)) := {surfaceRel FreeGroup.of}

/-- Standard presentation of the fundamental group of the closed orientable
surface of genus n+1. The relator is [s,w] [z₀,x₀] ... [zₙ₋₁,xₙ₋₁]. -/
abbrev Surface (n : ℕ) := PresentedGroup (surfaceRels n)

def base (n : ℕ) : Handle n → Surface n := PresentedGroup.of

theorem surface_relation (n : ℕ) :
    base n .s * base n .w = file (base n) n * base n .s := by
  have he := PresentedGroup.one_of_mem (rels := surfaceRels n)
    (x := surfaceRel FreeGroup.of) (Set.mem_singleton _)
  rw [surfaceRel,map_mul,map_mul,map_mul,map_inv,map_inv,map_file _ _ le_rfl] at he
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he)

def lift (f : Handle n → G) (h : f .s * f .w = file f n * f .s) : Surface n →* G :=
  PresentedGroup.toGroup (f := f) (by
    rintro r (rfl : r = surfaceRel FreeGroup.of)
    rw [surfaceRel,map_mul,map_mul,map_mul,map_inv,map_inv,map_file _ _ le_rfl]
    have he : (FreeGroup.lift f) ∘ FreeGroup.of = f := by
      funext i
      exact FreeGroup.lift_apply_of
    rw [he,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,h,mul_inv_cancel_right,mul_inv_cancel])

@[simp] theorem lift_base (f : Handle n → G) (h : f .s * f .w = file f n * f .s)
    (j : Handle n) : lift f h (base n j) = f j := PresentedGroup.toGroup.of _

end Parafree.Baumslag

end

/-!
## The handle maps and the telescoping surface relation
-/

noncomputable section

namespace Parafree.Baumslag

open Equiv

variable {G H : Type} [Group G] [Group H] {n : ℕ}

structure Frame (G : Type) [Group G] where
  s : G
  w : G
  x : G
  z : G
  law : s * w = pair x z * w * s

def frame : Frame Q where
  s := b⁻¹ * t
  w := a^2 * b^2
  x := (a*b)⁻¹
  z := a^2
  law := by
    have hc : t * (a^2 * b^2) = a^2 * b^2 * t := by rw [relation]; group
    rw [mul_assoc,hc,pair]
    group

namespace Frame

variable (B : Frame G)

def turn (i : ℕ) (g : G) : G := B.s^i * g * (B.s^i)⁻¹

def handle (n : ℕ) : Handle n → G
  | .s => B.s^n
  | .w => B.w
  | .x i => B.turn i.val B.x
  | .z i => B.turn i.val B.z

theorem turn_pair (i : ℕ) :
    pair (B.turn i B.x) (B.turn i B.z) * B.turn i B.w = B.turn (i+1) B.w := by
  have he : B.s * B.w * B.s⁻¹ = pair B.x B.z * B.w := by
    rw [B.law,mul_inv_cancel_right]
  calc
    _ = B.s^i * (pair B.x B.z * B.w) * (B.s^i)⁻¹ := by unfold turn pair; group
    _ = _ := by rw [← he,turn,pow_succ]; group

theorem telescope {i : ℕ} (hi : i ≤ n) : file (B.handle n) i = B.turn i B.w := by
  induction i with
  | zero => simp [turn,handle]
  | succ i ih =>
    rw [file_step _ hi,ih (by omega)]
    exact B.turn_pair i

theorem relation (n : ℕ) :
    B.handle n .s * B.handle n .w = file (B.handle n) n * B.handle n .s := by
  rw [B.telescope le_rfl]
  change B.s^n * B.w = (B.s^n * B.w * (B.s^n)⁻¹) * B.s^n
  group

def map (n : ℕ) : Surface n →* G := lift (B.handle n) (B.relation n)

@[simp] theorem map_base (j : Handle n) : B.map n (base n j) = B.handle n j :=
  lift_base _ _ _

end Frame

/-- It suffices to realize the regular action on a single copy. -/
theorem faithful {Ω : Type} (e : Surface n →* G) (ρ : G →* Perm Ω)
    (j : Surface n → Ω) (hj : Function.Injective j)
    (h : ∀ i g, ρ (e (base n i)) (j g) = j (base n i * g)) :
    Function.Injective e := by
  let L : Subgroup (Surface n) :=
    { carrier := {x | ∀ g, ρ (e x) (j g) = j (x*g)}
      one_mem' := by
        intro g
        simp
      mul_mem' := by
        intro x y hx hy g
        change ∀ g, ρ (e x) (j g) = j (x*g) at hx
        change ∀ g, ρ (e y) (j g) = j (y*g) at hy
        rw [map_mul,map_mul,Perm.mul_apply,hy,hx,mul_assoc]
      inv_mem' := by
        intro x hx g
        change ∀ g, ρ (e x) (j g) = j (x*g) at hx
        apply (ρ (e x)).injective
        rw [map_inv,map_inv,← Perm.mul_apply,mul_inv_cancel,Perm.one_apply,hx,mul_inv_cancel_left] }
  have hall (x g : Surface n) : ρ (e x) (j g) = j (x*g) :=
    (show ∀ g, ρ (e x) (j g) = j (x*g) from
      PresentedGroup.generated_by (surfaceRels n) L h x) g
  intro x y he
  apply hj
  simpa only [hall,mul_one] using congrArg (fun z => ρ z (j 1)) he

end Parafree.Baumslag

end

/-!
## Extending a handle action across six copies
-/

noncomputable section

namespace Parafree.Baumslag

open Equiv

variable {G H : Type} [Group G] [Group H] {n : ℕ}

inductive Sheet where
  | u | v | r | d | e | f

namespace Sheet

def other : Sheet → Sheet
  | u => v | v => u | r => d | d => r | e => f | f => e

def top : Sheet → Bool
  | u | r | e => true
  | v | d | f => false

variable {Ω : Type}

def flip (h k : Perm Ω) : Perm (Sheet × Ω) where
  toFun p := (other p.1,(if top p.1 then h else k) p.2)
  invFun p := (other p.1,(if top p.1 then k else h).symm p.2)
  left_inv := by rintro ⟨i,y⟩; cases i <;> simp [top,other]
  right_inv := by rintro ⟨i,y⟩; cases i <;> simp [top,other]

theorem flip_u (h k : Perm Ω) (y : Ω) : flip h k (u,y) = (v,h y) := rfl
theorem flip_v (h k : Perm Ω) (y : Ω) : flip h k (v,y) = (u,k y) := rfl

theorem flip_square (h k : Perm Ω) (i : Sheet) (y : Ω) :
    (flip h k ^ 2) (i,y) = (i,(if top i then k*h else h*k) y) := by
  cases i <;> rfl

def go (w : Perm Ω) : Sheet × Ω → Sheet × Ω
  | (u,y) => (v,y) | (v,y) => (r,y) | (r,y) => (u,w y)
  | (d,y) => (e,y) | (e,y) => (f,y) | (f,y) => (d,w y)

def back (w : Perm Ω) : Sheet × Ω → Sheet × Ω
  | (v,y) => (u,y) | (r,y) => (v,y) | (u,y) => (r,w.symm y)
  | (e,y) => (d,y) | (f,y) => (e,y) | (d,y) => (f,w.symm y)

def third (w : Perm Ω) : Perm (Sheet × Ω) where
  toFun := go w
  invFun := back w
  left_inv := by rintro ⟨i,y⟩; cases i <;> simp [go,back]
  right_inv := by rintro ⟨i,y⟩; cases i <;> simp [go,back]

theorem cube (w : Perm Ω) (i : Sheet) (y : Ω) :
    (third w ^ 3) (i,y) = (i,w y) := by cases i <;> rfl

variable (B : Frame (Perm Ω))

def A := flip (B.s⁻¹ * B.x * B.z) (B.x⁻¹ * B.s)

def B' := flip B.s⁻¹ (B.z⁻¹ * B.w * B.s)

theorem first :
    B.x⁻¹ * B.s * (B.s⁻¹ * B.x * B.z) * (B.z⁻¹ * B.w * B.s * B.s⁻¹) = B.w := by
  group

theorem second :
    B.s⁻¹ * B.x * B.z * (B.x⁻¹ * B.s) * (B.s⁻¹ * (B.z⁻¹ * B.w * B.s)) = B.w := by
  calc
    _ = B.s⁻¹ * (pair B.x B.z * B.w * B.s) := by unfold pair; group
    _ = B.w := by rw [← B.law,inv_mul_cancel_left]

theorem root : A B ^ 2 * B' B ^ 2 = third B.w ^ 3 := by
  apply Equiv.ext
  rintro ⟨i,y⟩
  rw [Perm.mul_apply,A,B',flip_square,flip_square,cube,← Perm.mul_apply]
  cases h : top i
  · simp only [Bool.false_eq_true,if_false,second]
  simp only [if_true,first]

def images : Letter → Perm (Sheet × Ω)
  | .a => A B
  | .b => B' B
  | .t => third B.w

def rep : Q →* Perm (Sheet × Ω) := extend (images B) (root B)

@[simp] theorem rep_a : rep B a = A B := extend_of _ _ _
@[simp] theorem rep_b : rep B b = B' B := extend_of _ _ _
@[simp] theorem rep_t : rep B t = third B.w := extend_of _ _ _

end Sheet

end Parafree.Baumslag

end
