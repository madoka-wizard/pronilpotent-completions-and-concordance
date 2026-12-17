module

public import Parafree.WeightDescent
import Lean.Elab.Tactic.Omega

/-!
# Finite windows and a test using the two opposite signs
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

variable {P : System T M} {m : ℕ} {a b g t : G} {x y : M.D}

namespace Window

variable (L : Window P m) (s : Bool)

def slice (x : M.D) (c : ℤ) : Set G :=
  {g | g ∈ T.H m ∧ P.part s m g x ≠ 0 ∧ (L.w s).val g ≤ c}

theorem finite_slice (h : L.Ready x) (c : ℤ) :
    Few (T.N m) (L.slice s x c) := by
  obtain ⟨u,hu,hu'⟩ := L.bottom s
  have ht : L.First s u := ⟨hu,hu'⟩
  obtain ⟨d,hd⟩ := L.lower s h ht
  have step (n : ℕ) : Few (T.N m) (L.slice s x (d - 1 + (n:ℤ))) := by
    induction n with
    | zero =>
      apply Few.empty.subset
      rintro g ⟨hg,hn,hc⟩
      have hh := hd g hg hn
      exfalso
      omega
    | succ n ih =>
      apply (((P.few_poly s h.2).union (ih.shifts L.F)).right u⁻¹).subset
      rintro g ⟨hg,hn,hc⟩
      refine ⟨g*u,?_,mul_inv_cancel_right _ _⟩
      by_cases hz : P.part s m (g*u) (x*L.f) = 0
      · obtain ⟨a,ha,h₁,h₂,_,hw⟩ := L.descend s ht h.1 hg hn hz
        exact Or.inr ⟨a,ha,h₁,h₂,by omega⟩
      exact Or.inl hz
  refine (step (c-d+1).toNat).subset ?_
  rintro g ⟨hg,hn,hc⟩
  exact ⟨hg,hn,by omega⟩

theorem clear_zero (hx : x ∈ hull M.act ⊤)
    (hz : ∀ g ∈ T.H m, (L.w s).val g ≤ L.B → P.part s m g x = 0)
    {g : G} (hg : g ∈ T.H m) (hw : (L.w s).val g ≤ 0) :
    P.part s m g (x*L.f) = 0 := by
  rw [L.convolution s g hx]
  apply Finset.sum_eq_zero
  intro t ht
  have hu := L.inside ht
  have hh : (L.w s).val (g*t⁻¹) ≤ L.B := by
    rw [(L.w s).diff hg hu]
    have : -L.B ≤ (L.w s).val t := L.bound t ht s
    omega
  rw [hz _ ((T.H m).mul_mem hg ((T.H m).inv_mem hu)) hh,zero_mul]

theorem two_signs (h : L.Ready x)
    (hz : ∀ s g, g ∈ T.H m → (L.w s).val g ≤ L.B → P.part s m g x = 0) :
    ∀ g ∈ T.H m, P.part false m g x = 0 := by
  apply L.vanish false h.1
  intro g hg
  rcases le_total (L.W.val g) 0 with hw|hw
  · exact L.clear_zero false h.1 (hz false) hg hw
  rw [P.poly_sign false true g h.2]
  exact L.clear_zero true h.1 (hz true) hg (neg_nonpos.mpr hw)

end Window

end Parafree.Fractions
