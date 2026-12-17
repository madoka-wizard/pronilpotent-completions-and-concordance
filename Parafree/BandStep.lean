module

public import Parafree.BandFactor
public import Parafree.FactorGate
import Lean.Elab.Tactic.Omega

/-!
# Retractions on the domains of returned conjugacy classes
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

variable {α : G ≃* G} {Y B : Finset G}

variable {D₀ : Subgroup G} {n : ℕ}

variable {a d : D} {m : ℕ}

open Factor

def Banded (α : G ≃* G) (U : Subgroup G) : Prop :=
  ∀ n, ∃ S : Set G, S.Finite ∧ Generates U (band α U n) S ∧ Extends U (band α U n) S ∧
    Generates (step α U) (band α U (n+1)) (α '' S) ∧
    Extends (step α U) (band α U (n+1)) (α '' S)

def via (α : G ≃* G) (n : ℕ) (g : G) : G ≃* G :=
  (α ^ n).trans (MulAut.conj g)

def returnGroup (α : G ≃* G) (U : Subgroup G) (n : ℕ) (g : G) :=
  core U (via α n g)

variable {g j : G}

theorem in_return : x ∈ returnGroup α U n g ↔ x ∈ U ∧ g * (α ^ n) x * g⁻¹ ∈ U := Iff.rfl

theorem pow_in_band (hx : x ∈ U) (α : G ≃* G) (n : ℕ) : (α ^ n) x ∈ band α U n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ',MulAut.mul_apply]
    exact step_in α ih

theorem via_le (hg : g ∈ band α U n) :
    U.map (via α n g).toMonoidHom ≤ band α U n := by
  intro x hx
  obtain ⟨x,hx₀,rfl⟩ := Subgroup.mem_map.mp hx
  exact (band α U n).mul_mem ((band α U n).mul_mem hg (pow_in_band hx₀ α n))
    ((band α U n).inv_mem hg)

theorem Banded.retracts (h : Banded α U) (hg : g ∈ band α U n) :
    Retracts (returnGroup α U n g) U := by
  obtain ⟨S,_,hs,he,_⟩ := h n
  exact Retracts.core_of hs he (via_le hg)

theorem Banded.related (h : Banded α U) (hr : ResiduallyP G 2)
    (hg : g ∈ band α U n) (hj : j ∈ band α U n) (hn : returnGroup α U n g ≠ ⊥)
    (ha : ann U (returnGroup α U n j) ⊆ ann U (returnGroup α U n g)) :
    ∃ a ∈ U, ∀ x ∈ returnGroup α U n g, a*x*a⁻¹ ∈ returnGroup α U n j := by
  obtain ⟨S,_,hs,he,_⟩ := h n
  apply related_of_ann hr hs he (via_le hg)
    ((band α U n).mul_mem hg ((band α U n).inv_mem hj)) _ hn ha
  intro x
  change j * (α ^ n) x * j⁻¹ =
    (g*j⁻¹)⁻¹ * (g * (α ^ n) x * g⁻¹) * (g*j⁻¹)
  simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]

end Parafree.Coherence
