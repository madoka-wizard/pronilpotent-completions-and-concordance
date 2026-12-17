module

public import Parafree.SignedWeight
public import Parafree.ComponentSums
public import Parafree.FiniteDenominator
import Lean.Elab.Tactic.Omega

/-!
# Choice of a denominator, character and symmetric cutoffs
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

variable {P : System T M} {m : ℕ} {a b g t : G} {x y : M.D}

structure Window (P : System T M) (m : ℕ) where
  f : M.D
  poly : Poly M.act (T.N m) (T.H m) f
  F : Finset G
  ne : F.Nonempty
  inside : (F : Set G) ⊆ T.H m
  apart : Apart (T.N m) F
  nonzero : ∀ t ∈ F, P.part false m t f ≠ 0
  expansion : f = ∑ t ∈ F, P.part false m t f
  W : Weight T m
  onto : W.Onto
  compatible : ∀ s a, a ∈ F → ∀ b ∈ F,
    T.Up s m (a*b⁻¹) → (W.signed s).val b < (W.signed s).val a
  B : ℤ
  bound : ∀ t ∈ F, ∀ s, -B ≤ (W.signed s).val t

namespace Window

variable (L : Window P m) (s : Bool)

abbrev w := L.W.signed s

def Ready (x : M.D) : Prop := x ∈ hull M.act ⊤ ∧ Poly M.act (T.N m) ⊤ (x*L.f)

theorem exists_for (P : System T M) (hn : ∃ g, g ∉ T.N m) (S : Finset M.D)
    (hs : ∀ z ∈ S, z ∈ hull M.act ⊤) :
    ∃ L : Window P m, ∀ z ∈ S, L.Ready z := by
  have ho := poly_right_ore (T.H m) (P.ind (i := m) le_rfl) (T.virtAb m)
  obtain ⟨f,hf,hne,h⟩ := common_denominator ho S hs
  obtain ⟨F,hF,hd,hz,he⟩ := P.finite_sum false (T.le _) hf
  have hn' : F.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at he
    exact hne he
  obtain ⟨W,hw,hc⟩ := Weight.both T hn F hF
  obtain ⟨B,hB⟩ := W.bound F
  exact ⟨⟨f,hf,F,hn',hF,hd,hz,he,W,hw,hc,B,hB⟩,fun z hz => ⟨hs z hz,h z hz⟩⟩

theorem bottom :
    ∃ t ∈ L.F, ∀ a ∈ L.F, a ≠ t → T.Up s m (a*t⁻¹) ∧ (L.w s).val t < (L.w s).val a := by
  obtain ⟨u,hu,hmin⟩ := L.F.exists_min_image (L.w s).val L.ne
  refine ⟨u,hu,fun a ha hne => ?_⟩
  have hn : a*u⁻¹ ∉ T.N m := fun h => hne (L.apart _ ha _ hu h)
  rcases T.up_or_down s hn with h | h
  · exact ⟨h,L.compatible s _ ha _ hu h⟩
  rw [mul_inv_rev,inv_inv] at h
  exact False.elim ((not_lt_of_ge (hmin _ ha)) (L.compatible s _ hu _ ha h))

theorem global : L.f ∈ hull M.act ⊤ := System.poly_global L.poly

theorem coefficient (g t : G) (hx : x ∈ hull M.act ⊤) :
    P.part s m g (x * P.part false m t L.f) =
      P.part s m (g*t⁻¹) x * P.part false m t L.f := by
  have h := P.trace_mem false m (mul_mem L.global (System.act_all _ t⁻¹))
  let a := P.trace false m (L.f*M.act t⁻¹)
  change P.part s m g (x*(a*M.act t)) = _ * (a*M.act t)
  rw [← mul_assoc,P.part_right,P.part_rscalar s _ hx h,mul_assoc]

theorem convolution (g : G) (hx : x ∈ hull M.act ⊤) :
    P.part s m g (x*L.f) =
      ∑ t ∈ L.F, P.part s m (g*t⁻¹) x * P.part false m t L.f := by
  calc
    _ = P.part s m g (x*∑ t ∈ L.F, P.part false m t L.f) :=
      congrArg (fun z => P.part s m g (x*z)) L.expansion
    _ = _ := by
      rw [Finset.mul_sum,P.part_sum s m g _ _
        (fun i _ => mul_mem hx (P.part_global false m i L.global))]
      exact Finset.sum_congr rfl fun t _ => L.coefficient s _ t hx

end Window

end Parafree.Fractions
