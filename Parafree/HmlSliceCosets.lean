module

public import Parafree.HmlSliceBounds
public import Parafree.PrimeCoefficients
public import Parafree.OpenCoordinates
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Integrality for every integer cutoff on either side
-/

noncomputable section

namespace Parafree.Fractions.Slice

open scoped Classical

variable {G : Type} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} (L : Window P m) {x y : M.D} {a : ℤ} {s : Bool}


theorem integral (hx : L.Ready x) (hi : x ∈ P.ring 0 m) (s : Bool) (a : ℤ) :
    ∃! y, Truncates L s a (L.core x) y ∧ y ∈ (M.on (T.H m)).range := by
  obtain ⟨S,hs⟩ := exists_truncation L (L.core_mem hx.1) s a
  refine ⟨_,⟨hs,sum_mem fun j _ => ?_⟩,fun y hy => unique L (L.core_mem hx.1) hy.1 hs⟩
  have hc := (M.on_iff P.prime L.W.kernel).mp (L.coeff_integral s hx hi j)
  exact mul_mem ((M.on_iff P.prime (T.H m)).mpr (hc.mono L.W.kernel_le))
    ⟨regular _ p (L.power j),M.on_reg _ _⟩

def Low (a : ℤ) (x y : M.D) : Prop :=
  Laurent L y ∧ (∀ n, a ≤ n → L.coeff true y n = 0) ∧
    (∀ n, n < a → L.coeff false (x-y) n = 0)

def High (a : ℤ) (x y : M.D) : Prop :=
  Laurent L y ∧ (∀ n, n < a → L.coeff false y n = 0) ∧
    (∀ n, a ≤ n → L.coeff true (x-y) n = 0)

theorem low_iff : Low L a x y ↔ Truncates L false a x y := Iff.rfl

theorem high_iff : High L a x y ↔ Truncates L true (1-a) x y := by
  unfold High Truncates
  simp only [orient,if_true,Bool.not_true]
  have hl (n : ℤ) : 1 - a ≤ -n ↔ n < a := by omega
  have hu (n : ℤ) : -n < 1-a ↔ a ≤ n := by omega
  simp only [hl,hu]

theorem both (hx : L.Ready x) (hi : x ∈ P.ring 0 m) (a : ℤ) :
    (∃! y, Low L a (L.core x) y ∧ y ∈ (M.on (T.H m)).range) ∧
    (∃! y, High L a (L.core x) y ∧ y ∈ (M.on (T.H m)).range) := by
  simp only [high_iff,low_iff]
  exact ⟨integral L hx hi false a,integral L hx hi true (1-a)⟩

end Parafree.Fractions.Slice

end

/-!
## Formula (4) simultaneously for every entry, translate and coset
-/

noncomputable section

namespace Parafree.Fractions.Slice

open scoped Classical

variable {G : Type} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} (L : Window P m) {x y : M.D} {a : ℤ} {s : Bool}


/-- Representatives of the right cosets are indexed by the quotient, since
the subgroup is normal. We allow all left translates, even outside the list. -/
def Coordinates (r : (G ⧸ T.H m) → G) (D : Finset M.D) : Prop :=
  (∀ g, ∃ t, ∃ a ∈ T.H m, g = a*r t) ∧
  ∀ x ∈ D, ∀ b : G, ∃ c : (G ⧸ T.H m) → M.D,
    (∀ i, c i ∈ L.DH) ∧
    (∀ [Fintype (G ⧸ T.H m)], ∑ i, c i * M.act (r i) = M.act b * x) ∧
    ∀ i (a : ℤ),
      (∃! y, Low L a (c i) y ∧ y ∈ (M.on (T.H m)).range) ∧
      (∃! y, High L a (c i) y ∧ y ∈ (M.on (T.H m)).range)

theorem formula4 (r : (G ⧸ T.H m) → G) (hr : ∀ g, ∃ t, ∃ a ∈ T.H m, g = a*r t)
    (D : Finset M.D) (hD : ∀ x ∈ D, x ∈ hull M.act ⊤)
    (h : ∀ x ∈ D, x ∈ P.ring 0 m ∧ ∀ t, L.Ready (x * M.act (r t)⁻¹)) :
    Coordinates L r D := by
  refine ⟨hr,fun x hx b => ?_⟩
  let f (i : G ⧸ T.H m) := M.act b * x * M.act (r i)⁻¹
  have hf (i) : L.Ready (f i) := by
    unfold f
    rw [mul_assoc]
    exact ((h x hx).2 i).left b
  have hg (b : G) : M.act b ∈ P.ring 0 m :=
    P.ring_act m (by rw [T.start];exact Subgroup.mem_top _)
  have hi (i) : f i ∈ P.ring 0 m := mul_mem (mul_mem (hg b) (h x hx).1) (hg _)
  exact ⟨L.core ∘ f,fun i => L.core_mem (hf i).1,
    L.independent.restore r hr (mul_mem (System.act_all _ b) (hD x hx)),
    fun i a => both L (hf i) (hi i) a⟩

end Parafree.Fractions.Slice

end
