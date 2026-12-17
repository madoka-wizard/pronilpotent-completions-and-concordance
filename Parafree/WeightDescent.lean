module

public import Parafree.ClearWindow
import Lean.Elab.Tactic.Omega

/-!
# Descent on the well-ordered set of nonzero components
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

variable {P : System T M} {m : ℕ} {a b g t : G} {x y : M.D}

namespace Window

variable (L : Window P m) (s : Bool)

def First (t : G) : Prop :=
  t ∈ L.F ∧ ∀ a ∈ L.F, a ≠ t → T.Up s m (a*t⁻¹) ∧ (L.w s).val t < (L.w s).val a

theorem descend (ht : L.First s t) (hx : x ∈ hull M.act ⊤)
    (hg : g ∈ T.H m) (hne : P.part s m g x ≠ 0)
    (hz : P.part s m (g*t) (x*L.f) = 0) :
    ∃ a ∈ L.F, let b := g*t*a⁻¹
               b ∈ T.H m ∧ P.part s m b x ≠ 0 ∧ T.Up s m (g*b⁻¹) ∧
                 (L.w s).val b < (L.w s).val g := by
  have he : ∃ a ∈ L.F, a ≠ t ∧ P.part s m (g*t*a⁻¹) x ≠ 0 := by
    by_contra! h
    rw [L.convolution s _ hx,Finset.sum_eq_single_of_mem _ ht.1] at hz
    · rw [mul_inv_cancel_right] at hz
      exact mul_ne_zero hne (L.nonzero _ ht.1) hz
    intro a ha hat
    rw [h a ha hat,zero_mul]
  obtain ⟨a,ha,hat,hne'⟩ := he
  have h₁ := L.inside ht.1
  have h₂ := L.inside ha
  have h₃ := (T.H m).mul_mem hg h₁
  obtain ⟨hu,hw⟩ := ht.2 a ha hat
  refine ⟨a,ha,(T.H m).mul_mem h₃ ((T.H m).inv_mem h₂),hne',?_,?_⟩
  · rw [mul_inv_rev,inv_inv,mul_inv_rev,← mul_assoc a,← mul_assoc g]
    exact hu.conjugate hg
  rw [(L.w s).diff h₃ h₂,(L.w s).mul _ hg _ h₁]
  omega

theorem vanish (hx : x ∈ hull M.act ⊤)
    (hz : ∀ t ∈ T.H m, P.part s m t (x*L.f) = 0) :
    ∀ t ∈ T.H m, P.part s m t x = 0 := by
  intro t ht
  by_contra hn
  let S := {g | g ∈ T.H m ∧ P.part s m g x ≠ 0}
  obtain ⟨g,⟨hg,hg'⟩,hmin⟩ := P.minimum s hx (show S.Nonempty from ⟨t,ht,hn⟩)
    (fun a ha => ha.2)
  obtain ⟨b,hb,hb'⟩ := L.bottom s
  obtain ⟨a,_,h₁,h₂,h₃,_⟩ := L.descend s (t := b) ⟨hb,hb'⟩ hx hg hg'
    (hz _ ((T.H m).mul_mem hg (L.inside hb)))
  exact hmin _ ⟨h₁,h₂⟩ h₃

theorem lower (h : L.Ready x) (ht : L.First s t) :
    ∃ d : ℤ, ∀ g ∈ T.H m, P.part s m g x ≠ 0 → d ≤ (L.w s).val g := by
  obtain ⟨c,hc⟩ := (L.w s).few_bound (P.few_poly s h.2)
  refine ⟨c - (L.w s).val t,fun b hb hn => ?_⟩
  by_contra! hh
  let S := {g | g ∈ T.H m ∧ P.part s m g x ≠ 0 ∧ (L.w s).val g < c - (L.w s).val t}
  obtain ⟨g,⟨hg,hg',hg''⟩,hmin⟩ := P.minimum s h.1 (show S.Nonempty from ⟨b,hb,hn,hh⟩)
    (fun a ha => ha.2.1)
  have he : P.part s m (g*t) (x*L.f) = 0 := by
    by_contra hne
    have hu := hc _ hne ((T.H m).mul_mem hg (L.inside ht.1))
    rw [(L.w s).mul _ hg _ (L.inside ht.1)] at hu
    omega
  obtain ⟨a,_,h₁,h₂,h₃,h₄⟩ := L.descend s ht h.1 hg hg' he
  exact hmin _ ⟨h₁,h₂,h₄.trans hg''⟩ h₃

end Window

end Parafree.Fractions
