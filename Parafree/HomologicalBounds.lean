module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Homology and dimension along a short exact sequence

The role of the two arguments of Tor is deliberately kept separate.
A projective coefficient object has zero positive homology because it
is a retract of a representation induced from the trivial subgroup.
-/

@[expose] public section

noncomputable section

namespace Parafree.Bounds

open CategoryTheory CategoryTheory.Limits

universe u

variable {k G : Type u} [CommRing k] [Group G]

def Vanishes (A : Rep.{u} k G) (d : ℕ) : Prop :=
  ∀ n : ℕ, d ≤ n → IsZero (groupHomology A n)

theorem retract {A B : Rep.{u} k G} (r : Retract A B) (n : ℕ)
    (h : IsZero (groupHomology B n)) : IsZero (groupHomology A n) := by
  let s := r.map (groupHomology.functor k G n)
  have hm : Mono s.i := mono_of_mono_fac s.retract
  exact @IsZero.of_mono _ _ _ _ _ s.i hm h

theorem induced_epi (A : Rep.{u} k G) (S : Subgroup G) :
    ∃ f : Rep.ind S.subtype (Rep.res S.subtype A) ⟶ A, Epi f := by
  let V := Rep.res S.subtype A
  let e := Rep.indResHomEquiv S.subtype V A
  let f := e.symm (𝟙 V)
  have he : e f = 𝟙 V := e.apply_symm_apply _
  refine ⟨f, (Rep.epi_iff_surjective _).mpr ?_⟩
  intro x
  exact ⟨Representation.IndV.mk S.subtype V.ρ 1 x,
    congrArg (fun h : V ⟶ V => h.hom x) he⟩

theorem projective (A : Rep.{u} k G) [Projective A] : Vanishes A 1 := by
  classical
  intro n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm]
  let S : Subgroup G := ⊥
  let _ : Subsingleton S := inferInstanceAs (Subsingleton (⊥ : Subgroup G))
  obtain ⟨f, hf⟩ := induced_epi A S
  let r : Retract A (Rep.ind S.subtype (Rep.res S.subtype A)) :=
    ⟨Projective.factorThru (𝟙 A) f, f, Projective.factorThru_comp _ _⟩
  apply retract r
  exact (isZero_groupHomology_succ_of_subsingleton (Rep.res S.subtype A) i).of_iso
    (groupHomology.indIso S _ (i + 1))

variable {S : ShortComplex (Rep.{u} k G)} (hs : S.ShortExact)

include hs

theorem middle {d : ℕ} (h₁ : Vanishes S.X₁ d) (h₃ : Vanishes S.X₃ d) :
    Vanishes S.X₂ d := by
  intro i hi
  exact (groupHomology.mapShortComplex₂_exact hs i).isZero_of_both_isZero
    (h₁ i hi) (h₃ i hi)

theorem right {d : ℕ} (h₁ : Vanishes S.X₁ d) (h₂ : Vanishes S.X₂ (d + 1)) :
    Vanishes S.X₃ (d + 1) := by
  rintro (_|n) hn
  · exact (Nat.not_succ_le_zero _ hn).elim
  · let _ := groupHomology.mono_δ_of_isZero hs n (h₂ (n+1) hn)
    exact IsZero.of_mono (groupHomology.δ hs (n+1) n rfl)
      (h₁ n (Nat.le_of_succ_le_succ hn))

theorem right_of_mono (h₁ : Vanishes S.X₁ 1) (h₂ : Vanishes S.X₂ 1)
    (hm : Mono ((Rep.coinvariantsFunctor k G).map S.f)) :
    Vanishes S.X₃ 1 := by
  intro i hi
  by_cases h : i = 1
  · subst i
    have hm' : Mono (groupHomology.map (MonoidHom.id G) S.f 0) := by
      apply mono_of_mono_fac (groupHomology.map_id_comp_H0Iso_hom S.f)
    let _ := groupHomology.mono_δ_of_isZero hs 0 (h₂ 1 le_rfl)
    apply IsZero.of_mono_eq_zero (groupHomology.δ hs 1 0 rfl)
    apply (cancel_mono (groupHomology.map (MonoidHom.id G) S.f 0)).mp
    rw [zero_comp]
    exact (groupHomology.mapShortComplex₁ hs (show 0 + 1 = 1 from rfl)).zero
  · exact right hs h₁ (fun n hn => h₂ n (by omega)) i (by omega)

end Parafree.Bounds
