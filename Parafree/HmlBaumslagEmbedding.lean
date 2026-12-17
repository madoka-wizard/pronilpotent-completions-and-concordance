module

public import Parafree.HmlBaumslagGroups
public import Mathlib.Data.Fin.SuccPred
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Recovering the prescribed action on the first sheet
-/

noncomputable section

namespace Parafree.Baumslag

open Equiv

variable {G H : Type} [Group G] [Group H] {n : ℕ}

namespace Sheet

variable {Ω : Type}

def OnFirst (f : Perm (Sheet × Ω)) (g : Perm Ω) : Prop :=
  ∀ y, f (u,y) = (u,g y)

namespace OnFirst

variable {f f' : Perm (Sheet × Ω)} {g g' : Perm Ω}

theorem mul (h : OnFirst f g) (k : OnFirst f' g') : OnFirst (f*f') (g*g') := by
  intro y
  rw [Perm.mul_apply,k y,h (g' y),Perm.mul_apply]

theorem inv (h : OnFirst f g) : OnFirst f⁻¹ g⁻¹ := by
  intro y
  apply f.injective
  rw [← Perm.mul_apply,mul_inv_cancel,Perm.one_apply,h (g⁻¹ y),← Perm.mul_apply,
    mul_inv_cancel,Perm.one_apply]

theorem pow (h : OnFirst f g) (n : ℕ) : OnFirst (f^n) (g^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact fun _ => rfl
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

end OnFirst

variable (B : Frame (Perm Ω))

theorem rep_s : OnFirst (rep B frame.s) B.s := by
  change OnFirst (rep B (b⁻¹*t)) _
  rw [map_mul,map_inv,rep_b,rep_t]
  intro y
  rw [Perm.mul_apply]
  apply (B' B).injective
  rw [← Perm.mul_apply,mul_inv_cancel,Perm.one_apply,B',flip_u,
    ← Perm.mul_apply,inv_mul_cancel,Perm.one_apply]
  rfl

theorem rep_w : OnFirst (rep B frame.w) B.w := by
  change OnFirst (rep B (a^2*b^2)) _
  rw [relation,map_pow,rep_t]
  exact cube B.w u

theorem rep_x : OnFirst (rep B frame.x) B.x := by
  change OnFirst (rep B (a*b)⁻¹) _
  rw [map_inv,map_mul,rep_a,rep_b]
  suffices he : OnFirst (A B * B' B) B.x⁻¹ by simpa only [inv_inv] using he.inv
  intro y
  rw [Perm.mul_apply,B',flip_u,A,flip_v,← Perm.mul_apply,mul_inv_cancel_right]

theorem rep_z : OnFirst (rep B frame.z) B.z := by
  change OnFirst (rep B (a^2)) _
  rw [map_pow,rep_a,A]
  intro y
  have he : B.x⁻¹ * B.s * (B.s⁻¹ * B.x * B.z) = B.z := by group
  rw [flip_square]
  change (u,(B.x⁻¹ * B.s * (B.s⁻¹ * B.x * B.z)) y) = _
  rw [he]

theorem rep_handle (j : Handle n) :
    OnFirst (rep B (frame.map n (base n j))) (B.handle n j) := by
  rw [Frame.map_base]
  cases j with
  | s =>
    rw [Frame.handle,map_pow]
    exact (rep_s B).pow n
  | w => exact rep_w B
  | x i =>
    simp only [Frame.handle,Frame.turn,map_mul,map_inv,map_pow]
    exact (((rep_s B).pow _).mul (rep_x B)).mul ((rep_s B).pow _).inv
  | z i =>
    simp only [Frame.handle,Frame.turn,map_mul,map_inv,map_pow]
    exact (((rep_s B).pow _).mul (rep_z B)).mul ((rep_s B).pow _).inv

end Sheet

end Parafree.Baumslag

end

/-!
## The cyclic permutation of the n sheets of a surface cover
-/

noncomputable section

namespace Parafree.Baumslag

open Equiv

variable {G H : Type} [Group G] [Group H] {n : ℕ}

namespace Cycle

abbrev Space (n : ℕ) (G : Type) := Fin (n+1) × G

def step (s : G) (p : Space n G) : Space n G :=
  if h : p.1.val = 0 then (Fin.last n,s*p.2) else (⟨p.1.val-1,by omega⟩,p.2)

def unstep (s : G) (p : Space n G) : Space n G :=
  if h : p.1.val < n then (⟨p.1.val+1,by omega⟩,p.2) else (0,s⁻¹*p.2)

theorem step_zero (s g : G) : step s (0,g) = (Fin.last n,s*g) := by
  simp [step]

theorem step_succ (s g : G) {i : ℕ} (h : i < n) :
    step (n := n) s (⟨i+1,by omega⟩,g) = (⟨i,by omega⟩,g) := by
  simp [step]

theorem step_unstep (s : G) (p : Space n G) : step s (unstep s p) = p := by
  obtain ⟨⟨i,hi⟩,g⟩ := p
  by_cases h : i < n
  · simp only [unstep,dif_pos h]
    exact step_succ s g h
  have he : i = n := by omega
  subst i
  simp [unstep,step_zero,Fin.last]

theorem unstep_step (s : G) (p : Space n G) : unstep s (step s p) = p := by
  obtain ⟨⟨i,hi⟩,g⟩ := p
  cases i with
  | zero =>
    change unstep s (step s (0,g)) = _
    rw [step_zero]
    simp [unstep]
  | succ i =>
    have h : i < n := by omega
    rw [step_succ s g h]
    simp [unstep,h]

def shift (s : G) : Perm (Space n G) := ⟨step s,unstep s,unstep_step s,step_unstep s⟩

theorem shift_zero (s g : G) : shift s (0,g) = (Fin.last n,s*g) := step_zero s g

theorem shift_succ (s g : G) {i : ℕ} (h : i < n) :
    shift (n := n) s (⟨i+1,by omega⟩,g) = (⟨i,by omega⟩,g) := step_succ s g h

theorem down (s g : G) {i : ℕ} (hi : i < n+1) :
    (shift (n := n) s ^ i) (⟨i,hi⟩,g) = (0,g) := by
  induction i with
  | zero => rw [pow_zero]; rfl
  | succ i ih =>
    rw [pow_succ,Perm.mul_apply,shift_succ s g (show i < n by omega)]
    exact ih (by omega)

theorem lap (s g : G) :
    (shift (n := n) s ^ (n+1)) (0,g) = (0,s*g) := by
  rw [pow_succ,Perm.mul_apply,shift_zero]
  exact down _ _ (Nat.lt_succ_self n)

theorem up (s g : G) (i : Fin (n+1)) :
    ((shift (n := n) s ^ i.val)⁻¹) (0,g) = (i,g) := by
  apply (shift (n := n) s ^ i.val).injective
  rw [← Perm.mul_apply,mul_inv_cancel,Perm.one_apply]
  exact (down _ _ i.isLt).symm

def diag (f : Fin (n+1) → G) : Perm (Space n G) where
  toFun p := (p.1,f p.1 * p.2)
  invFun p := (p.1,(f p.1)⁻¹ * p.2)
  left_inv := by rintro ⟨i,g⟩; simp
  right_inv := by rintro ⟨i,g⟩; simp

theorem diag_at (f : Fin (n+1) → G) (i : Fin (n+1)) (g : G) :
    diag f (i,g) = (i,f i * g) := rfl

theorem diag_pair (f k : Fin (n+1) → G) (i : Fin (n+1)) (g : G) :
    pair (diag f) (diag k) (i,g) = (i,pair (f i) (k i) * g) := by
  change (i,f i * (k i * ((f i)⁻¹ * ((k i)⁻¹ * g)))) = _
  simp only [pair,mul_assoc]

theorem turn_diag (f : Fin (n+1) → G) (i : Fin (n+1)) (s g : G) :
    (shift (n := n) s ^ i.val * diag f * (shift (n := n) s ^ i.val)⁻¹ : Perm (Space n G)) (0,g) = (0,f i * g) := by
  rw [Perm.mul_apply,up s g i,Perm.mul_apply,diag_at]
  exact down _ _ i.isLt

end Cycle

end Parafree.Baumslag

end

/-!
## Injectivity for every closed orientable surface presentation
-/

noncomputable section

namespace Parafree.Baumslag

open Equiv

variable {G H : Type} [Group G] [Group H] {n : ℕ}

namespace Cycle

variable (f : Handle (n+1) → G)

def loop : Perm (Space n G) := diag fun i => file f i.val

def arm : Perm (Space n G) := diag fun i => f (.x i)

def leg : Perm (Space n G) := diag fun i => f (.z i)

theorem law (h : f .s * f .w = file f (n+1) * f .s) :
    shift (f .s) * loop f = pair (arm f) (leg f) * loop f * shift (f .s) := by
  apply Equiv.ext
  rintro ⟨⟨i,hi⟩,g⟩
  cases i with
  | zero =>
    change (shift (f .s) * loop f : Perm (Space n G)) (0,g) =
      (pair (arm f) (leg f) * loop f * shift (f .s) : Perm (Space n G)) (0,g)
    rw [Perm.mul_apply,loop,diag_at,shift_zero,Perm.mul_apply,shift_zero,
      Perm.mul_apply,diag_at,arm,leg,diag_pair]
    change (Fin.last n,f .s * (f .w * g)) =
      (Fin.last n,pair (f (.x (Fin.last n))) (f (.z (Fin.last n))) * (file f n * (f .s * g)))
    rw [← mul_assoc,h,file_step _ (Nat.lt_succ_self n)]
    simp only [Fin.last,mul_assoc]
  | succ i =>
    have hi' : i < n := by omega
    rw [Perm.mul_apply,loop,diag_at,shift_succ _ _ hi',Perm.mul_apply,
      shift_succ _ _ hi',Perm.mul_apply,diag_at,arm,leg,diag_pair]
    simp only [file_step f (show i < n+1 by omega),mul_assoc]

def realize (h : f .s * f .w = file f (n+1) * f .s) : Frame (Perm (Space n G)) :=
  ⟨shift (f .s),loop f,arm f,leg f,law f h⟩

theorem on_base (h : f .s * f .w = file f (n+1) * f .s) (j : Handle (n+1)) (g : G) :
    ((realize f h).handle (n+1) j) (0,g) = (0,f j * g) := by
  cases j with
  | s => exact lap _ _
  | w => rfl
  | x i => exact turn_diag (fun i => f (.x i)) i (f .s) g
  | z i => exact turn_diag (fun i => f (.z i)) i (f .s) g

end Cycle

theorem injective (n : ℕ) : Function.Injective (frame.map (n+1)) := by
  let f := base (n+1)
  let B := Cycle.realize f (surface_relation (n+1))
  let j : Surface (n+1) → Sheet × Cycle.Space n (Surface (n+1)) :=
    fun g => (.u,0,g)
  refine faithful _ (Sheet.rep B) j (fun _ _ h => congrArg (fun p => p.2.2) h) ?_
  intro i g
  exact (Sheet.rep_handle B i (0,g)).trans
    (congrArg (fun p => (Sheet.u,p)) (Cycle.on_base f (surface_relation _) i g))

/-- The surface presentation of genus g embeds in the indicated one-relator group.
No normal form theorem or topological covering argument is needed. -/
theorem proposition25 (g : ℕ) (hg : 2 ≤ g) :
    ∃ e : Surface (g-1) →* Q, Function.Injective e := by
  obtain ⟨n,hn⟩ : ∃ n, g-1 = n+1 := ⟨g-2,by omega⟩
  rw [hn]
  exact ⟨_,injective n⟩

end Parafree.Baumslag

end
