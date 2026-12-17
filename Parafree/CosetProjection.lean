module

public import Parafree.NestedCoefficients
import Lean.Elab.Tactic.Omega

/-!
# Projection to a coset of a rational kernel
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

namespace System

variable (P : System T M) {i j m : ℕ} {x y : M.D}

variable (s : Bool)

theorem act_all {D : Type*} [DivisionRing D] (σ : G →* D) (g : G) : σ g ∈ hull σ ⊤ :=
  in_hull (Subgroup.mem_top g)

noncomputable def part (m : ℕ) (g : G) (x : M.D) :=
  P.trace s m (x*M.act g⁻¹)*M.act g

theorem part_ne (m : ℕ) (g : G) :
    P.part s m g x ≠ 0 ↔ P.trace s m (x*M.act g⁻¹) ≠ 0 := by
  simp only [part,ne_eq,mul_eq_zero,act_ne_zero,or_false]

@[simp] theorem part_zero (m : ℕ) (g : G) : P.part s m g 0 = 0 := by
  rw [part,zero_mul,trace_zero,zero_mul]

theorem part_add (m : ℕ) (g : G) (hx : x ∈ hull M.act ⊤) (hy : y ∈ hull M.act ⊤) :
    P.part s m g (x+y) = P.part s m g x + P.part s m g y := by
  rw [part,add_mul,P.trace_add s _ (mul_mem hx (act_all _ _)) (mul_mem hy (act_all _ _)),add_mul]
  rfl

theorem part_scalar (g : G) (hx : x ∈ hull M.act ⊤) (hy : y ∈ hull M.act (T.N m)) :
    P.part s m g (y*x) = y*P.part s m g x := by
  rw [part,mul_assoc,P.trace_mul_left s (mul_mem hx (act_all _ _)) hy,mul_assoc]
  rfl

theorem part_right (m : ℕ) (g t : G) (x : M.D) :
    P.part s m g (x*M.act t) = P.part s m (g*t⁻¹) x * M.act t := by
  rw [part,part,mul_assoc,← map_mul,mul_inv_rev,inv_inv,mul_assoc,← map_mul,inv_mul_cancel_right]

theorem part_left (g : G) {t : G} (ht : t ∈ T.H m) (hx : x ∈ hull M.act ⊤) :
    P.part s m g (M.act t*x) = M.act t * P.part s m (t⁻¹*g) x := by
  have he : M.act t*x*M.act g⁻¹ = conj M.act t (x*M.act (t⁻¹*g)⁻¹) := by
    change _ = M.act t * (x*M.act (t⁻¹*g)⁻¹) * M.act t⁻¹
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_assoc,mul_assoc,← map_mul,mul_inv_cancel_right]
  rw [part,he,P.trace_conj s ht (mul_mem hx (act_all _ _)),part]
  change M.act t * P.trace s m (x*M.act (t⁻¹*g)⁻¹) * M.act t⁻¹ * M.act g = _
  rw [mul_assoc,← map_mul,mul_assoc]

theorem part_same {g t : G} (he : g*t⁻¹ ∈ T.N m) (hx : x ∈ hull M.act ⊤) :
    P.part s m g x = P.part s m t x := by
  have hh : x*M.act t⁻¹ = x*M.act g⁻¹*M.act (g*t⁻¹) := by
    rw [mul_assoc,← map_mul,inv_mul_cancel_left]
  rw [part,part,hh,P.trace_mul_right s (mul_mem hx (act_all _ _)) (in_hull he),
    mul_assoc,← map_mul,inv_mul_cancel_right]

open scoped Classical in
theorem part_act (m : ℕ) (g t : G) :
    P.part s m g (M.act t) = if t*g⁻¹ ∈ T.N m then M.act t else 0 := by
  rw [part,← map_mul,P.trace_act]
  split
  · rw [← map_mul,inv_mul_cancel_right]
  rw [zero_mul]

end System

end Parafree.Fractions
