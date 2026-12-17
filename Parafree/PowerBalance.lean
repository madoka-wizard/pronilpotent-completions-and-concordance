module

public import Parafree.WideCompatible
public import Parafree.MappingBalance
import Lean.Elab.Tactic.Omega

/-!
# Detection of identities with a stable letter of larger height
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {χ : G →* Multiplicative ℤ} {s : Splitting χ} {U : Subgroup χ.ker}
    {X : Type u} [Group X] {f : χ.ker → X} {a d : X} {m : ℕ} {Y : Finset χ.ker}
    {D₀ : Subgroup χ.ker}

def action (s : Splitting χ) : χ.ker ≃* χ.ker := MulAut.conjNormal s.t

theorem action_pow (s : Splitting χ) (m : ℕ) (b : χ.ker) :
    ((action s ^ m) b).val = (s.t ^ m) * b.val * (s.t ^ m)⁻¹ := by
  unfold action
  rw [← map_pow]
  rfl

theorem power_identity [IsFreeGroup χ.ker] (hr : ResiduallyP χ.ker 2)
    (hu : U.FG) (hd : D₀ ≤ U) (hy : Generates U (step (action s) U) Y)
    (hm : Optimum (action s) D₀ Y.card) (hpos : 0 < m)
    (hf : Law (band (action s) U m) f)
    (ha : ∀ x ∈ U, f ((action s ^ m) x) = a * f x * a⁻¹)
    (h : Balanced (action s ^ m) (band (action s) U m) f a χ.ker.subtype (s.t ^ m) 1 d) :
    d = 1 := by
  obtain ⟨i,j,x,b,hx,h₁,h₂⟩ := h
  rw [mul_one] at h₁
  have he := congrArg (fun y => (χ y).toAdd) h₁
  change (χ ((s.t ^ m) ^ i)).toAdd = (χ (x.val * (s.t ^ m) ^ j)).toAdd at he
  rw [← pow_mul,← pow_mul,s.height_power,map_mul,toAdd_mul,
    MonoidHom.mem_ker.mp x.property,toAdd_one,zero_add,s.height_power] at he
  have hi : i = j := Nat.eq_of_mul_eq_mul_left hpos (Int.ofNat_injective he)
  subst i
  have he' : x = 1 := by
    apply Subtype.ext
    exact mul_right_cancel (show x.val * (s.t^m)^j = (1 : G) * (s.t^m)^j by
      rw [one_mul];exact h₁.symm)
  subst x
  have hn := compatible_power hr hu hd hy hm hpos hf ha
  rw [Positive.identity hn hx,one_mul] at h₂
  exact mul_left_cancel (h₂.trans (mul_one _).symm)

end Parafree.Coherence
