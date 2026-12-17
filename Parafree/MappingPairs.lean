module

public import Parafree.CoherentLimit
import Lean.Elab.Tactic.Omega

/-!
# Simultaneous normal forms in the group and the presentation
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

variable {α : G ≃* G} {Y B : Finset G}

variable {D₀ : Subgroup G} {n : ℕ}

variable {f g : G → D} {a d : D} {m : ℕ}

variable {L : Type w} [Group L] {q : G →* L} {t u₁ u₂ : L} {b : D}

def Balanced (α : G ≃* G) (U : Subgroup G) (f : G → D) (a : D)
    (q : G →* L) (t : L) (u : L) (v : D) : Prop :=
  ∃ (m n : ℕ) (x : G) (d : D), Positive α U f a x d ∧
    t^m * u = q x * t^n ∧ a^m * v = d * a^n

theorem shift_simultaneous (ht : ∀ x, q (α x) = t * q x * t⁻¹)
    (hx : Positive α U f a x d) (m : ℕ) :
    ∃ (y : G) (b : D), Positive α U f a y b ∧
      t^m * q x = q y * t^m ∧ a^m * d = b * a^m := by
  induction m with
  | zero => exact ⟨x,d,hx,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨y,b,hy,h₁,h₂⟩ := ih
    refine ⟨α y,a*b*a⁻¹,hy.shift,?_,?_⟩
    · rw [pow_succ',mul_assoc,h₁,ht]
      simp only [mul_assoc,inv_mul_cancel_left]
    rw [pow_succ',mul_assoc,h₂]
    simp only [mul_assoc,inv_mul_cancel_left]

theorem balance_mul_aux {x y t b c b' c' : L} {m n i j : ℕ}
    (h₁ : t^m * x = b * t^n) (h₂ : t^i * y = c * t^j)
    (h₃ : t^i * b = b' * t^i) (h₄ : t^n * c = c' * t^n) :
    t^(i+m) * (x*y) = b' * c' * t^(n+j) := by
  calc
    _ = t^i * (t^m * x) * y := by rw [pow_add];simp only [mul_assoc]
    _ = (t^i * b) * t^n * y := by rw [h₁,mul_assoc (t^i) b]
    _ = b' * (t^(n+i) * y) := by
      rw [h₃,Nat.add_comm n i,pow_add];simp only [mul_assoc]
    _ = b' * (t^n * (t^i * y)) := by rw [pow_add,mul_assoc (t^n)]
    _ = _ := by rw [h₂,← mul_assoc (t^n),h₄,pow_add];simp only [mul_assoc]

theorem balance_inv_aux {x y t : L} {m n : ℕ} (h : t^m * x = y * t^n) :
    t^n * x⁻¹ = y⁻¹ * t^m := by
  have he : t^n = y⁻¹ * (t^m * x) := by rw [h,inv_mul_cancel_left]
  rw [he,← mul_assoc,mul_inv_cancel_right]

namespace Balanced

theorem mul (ht : ∀ x, q (α x) = t * q x * t⁻¹)
    (h : Balanced α U f a q t u₁ d) (h' : Balanced α U f a q t u₂ b) :
    Balanced α U f a q t (u₁*u₂) (d*b) := by
  obtain ⟨m,n,x,c,hx,h₁,h₂⟩ := h
  obtain ⟨i,j,y,e,hy,h₃,h₄⟩ := h'
  obtain ⟨x',c',hx',h₅,h₆⟩ := shift_simultaneous ht hx i
  obtain ⟨y',e',hy',h₇,h₈⟩ := shift_simultaneous ht hy n
  exact ⟨i+m,n+j,x'*y',c'*e',hx'.mul hy',by rw [map_mul];exact balance_mul_aux h₁ h₃ h₅ h₇,
    balance_mul_aux h₂ h₄ h₆ h₈⟩

theorem inv (h : Balanced α U f a q t u₁ d) :
    Balanced α U f a q t u₁⁻¹ d⁻¹ := by
  obtain ⟨m,n,x,c,hx,h₁,h₂⟩ := h
  exact ⟨n,m,x⁻¹,c⁻¹,hx.inv,by rw [map_inv];exact balance_inv_aux h₁,balance_inv_aux h₂⟩

theorem base (hx : x ∈ U) : Balanced α U f a q t (q x) (f x) :=
  ⟨0,0,x,f x,.base hx,by simp,by simp⟩

theorem one : Balanced α U f a q t 1 1 :=
  ⟨0,0,1,1,.one,by simp,by simp⟩

theorem letter : Balanced α U f a q t t a :=
  ⟨0,1,1,1,.one,by simp,by simp⟩

end Balanced

end Parafree.Coherence
