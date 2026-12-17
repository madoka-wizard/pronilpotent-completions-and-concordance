module

public import Parafree.MappingPairs
public import Parafree.Torus
import Lean.Elab.Tactic.Omega

/-!
# Detecting the identity by height and a finite band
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

namespace Balanced

theorem pow (ht : ∀ x, q (α x) = t * q x * t⁻¹)
    (h : Balanced α U f a q t u₁ d) (n : ℕ) :
    Balanced α U f a q t (u₁^n) (d^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact one
  | succ n ih => rw [pow_succ,pow_succ];exact mul ht ih h

theorem power (ht : ∀ x, q (α x) = t * q x * t⁻¹) (z : ℤ) :
    Balanced α U f a q t (t^z) (a^z) := by
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast,zpow_natCast];exact pow ht letter n
  | negSucc n => rw [zpow_negSucc,zpow_negSucc];exact (pow ht letter (n+1)).inv

variable {χ : L →* Multiplicative ℤ} {s : Splitting χ}
    {β : χ.ker ≃* χ.ker} {B : Subgroup χ.ker} {k : χ.ker → D}

theorem trivial_of_balance (hn : ∀ n, ∃ g, Compatible β B k a n g)
    (h : Balanced β B k a χ.ker.subtype s.t 1 d) : d = 1 := by
  obtain ⟨m,n,x,c,hx,h₁,h₂⟩ := h
  rw [mul_one] at h₁
  have he := congrArg (fun y => (χ y).toAdd) h₁
  change (χ (s.t ^ m)).toAdd = (χ (x.val * s.t ^ n)).toAdd at he
  rw [s.height_power,map_mul,toAdd_mul,MonoidHom.mem_ker.mp x.property,toAdd_one,
    zero_add,s.height_power] at he
  have hm : m = n := by exact_mod_cast he
  subst m
  have he' : x = 1 := by
    apply Subtype.ext
    exact mul_right_cancel (show x.val * s.t^n = (1 : L) * s.t^n by rw [one_mul];exact h₁.symm)
  subst x
  rw [Positive.identity hn hx,one_mul] at h₂
  exact mul_left_cancel (h₂.trans (mul_one _).symm)

theorem kernel_inclusion {S : Type u} (π : FreeGroup S →* L) (φ : FreeGroup S →* D)
    (ht : ∀ x, χ.ker.subtype (β x) = s.t * x.val * s.t⁻¹)
    (hn : ∀ n, ∃ g, Compatible β B k a n g)
    (hgen : ∀ i, Balanced β B k a χ.ker.subtype s.t (π (FreeGroup.of i)) (φ (FreeGroup.of i))) :
    π.ker ≤ φ.ker := by
  have h (u : FreeGroup S) : Balanced β B k a χ.ker.subtype s.t (π u) (φ u) := by
    induction u using FreeGroup.induction_on with
    | C1 => rw [map_one,map_one];exact one
    | of i => exact hgen i
    | inv_of i _ => rw [map_inv,map_inv];exact (hgen i).inv
    | mul x y hx hy => rw [map_mul,map_mul];exact mul ht hx hy
  intro u hu
  have hh := h u
  rw [MonoidHom.mem_ker.mp hu] at hh
  exact MonoidHom.mem_ker.mpr (trivial_of_balance (s := s) hn hh)

end Balanced

end Parafree.Coherence
