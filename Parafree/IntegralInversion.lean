module

public import Parafree.IntegralMonomials
import Lean.Elab.Tactic.Omega

/-!
# Only finitely many leading coefficients have to be inverted
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

namespace System

variable (P : System T M) {i j m : ℕ} {x y : M.D}

theorem right_reps (H : Subgroup G) :
    ∃ r : (G ⧸ H) → G, ∀ g : G, ∃ t, ∃ h ∈ H, g = h*r t := by
  refine ⟨fun t => (Quotient.out t)⁻¹,fun g => ?_⟩
  let t : G ⧸ H := ↑g⁻¹
  have he : (↑g⁻¹ : G ⧸ H) = ↑(Quotient.out t) := (Quotient.out_eq t).symm
  exact ⟨t,g*Quotient.out t,by simpa using QuotientGroup.eq.mp he,by simp⟩

theorem inv_deeper (n : ℕ) (hx : x ∈ P.ring i n) : ∃ m, x⁻¹ ∈ P.ring i m := by
  induction n generalizing i x with
  | zero => exact P.inv_base hx
  | succ n ih =>
    by_cases hn : x = 0
    · exact ⟨0,by rw [hn,inv_zero];exact zero_mem _⟩
    have hu := P.mem_next.mp hx
    obtain ⟨r,hr⟩ := right_reps (T.H i)
    let I := Bool × (G ⧸ T.H i)
    let z (t : I) := conj M.act (r t.2) x
    have hz (t : I) : z t ∈ hull M.act (T.N i) := conj_mem _ hu.1
    have hn' (t : I) : z t ≠ 0 := (map_ne_zero_iff _ (conj M.act (r t.2)).injective).mpr hn
    choose g hg he _ using fun t : I => (P.axis i t.1).lead (hz t) (hn' t)
    let a (t : I) := (P.axis i t.1).take (z t*M.act (g t)⁻¹)
    have ha (t : I) : a t ∈ P.ring (i+1) n :=
      ((P.axis i t.1).fits_iff _ (hz t)).mp (hu.2 _ _) _ (hg t)
    obtain ⟨m,hm⟩ := P.simultaneous (i+1) (fun t => (a t)⁻¹) (fun t => ih (ha t))
    let l := max n m
    have hf (t : I) : (P.axis i t.1).Fits (P.bundle (i+1) l) (z t)⁻¹ := by
      exact Axis.fits_inv (hz t) (hn' t)
        (Axis.fits_mono (P.mono (i+1) (le_max_left n m)) (hz t) (hu.2 _ _))
        (hg t) (he t) (P.mono (i+1) (le_max_right n m) (hm t))
    refine ⟨l+1,P.mem_next.mpr ⟨inv_mem hu.1,fun s b => ?_⟩⟩
    obtain ⟨t,c,hc,rfl⟩ := hr b
    rw [← Coeff.conj_iter,map_inv₀ (conj M.act (r t))]
    exact Axis.fits_conj (P.preserves s hc) (inv_mem (hz (s,t))) (hf (s,t))

theorem eventual (i : ℕ) (hx : x ∈ hull M.act (T.N i)) :
    ∃ n, x ∈ P.ring i n := by
  unfold hull at hx
  induction hx using Subfield.closure_induction with
  | mem _ h =>
    obtain ⟨g,hg,rfl⟩ := h
    exact ⟨0,P.ring_act _ hg⟩
  | one => exact ⟨0,one_mem _⟩
  | neg _ _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n,neg_mem hn⟩
  | inv _ _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact P.inv_deeper n hn
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨n,hn⟩ := h₁
    obtain ⟨m,hm⟩ := h₂
    exact ⟨max n m,add_mem (P.mono i (le_max_left _ _) hn) (P.mono i (le_max_right _ _) hm)⟩
  | mul _ _ _ _ h₁ h₂ =>
    obtain ⟨n,hn⟩ := h₁
    obtain ⟨m,hm⟩ := h₂
    exact ⟨max n m,mul_mem (P.mono i (le_max_left _ _) hn) (P.mono i (le_max_right _ _) hm)⟩

end System

end Parafree.Fractions
