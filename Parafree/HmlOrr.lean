module

public import Parafree.HmlIdentify
public import Parafree.HmlLink
public import Parafree.HmlRationalRank
import Lean.Elab.Tactic.Omega

/-!
# Integral homology of the bar cofiber and the smaller cofiber
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Orr

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {F G : Type} [Group F] [Group G]

/-- The homotopy cofiber of the map of integral bar complexes.
Its homology uses the reduced convention for the cofiber. -/
abbrev reduced (j : F →* G) := homotopyCofiber (barMap j)

/-- Section 7, homology computation. -/
theorem moore (α : Type) [Finite α] :
    let j := unit (FreeGroup α)
    Subgroup.normalClosure (Set.range j) = ⊤ ∧
    Nonempty (Surface.second ℤ (P α) ≅ (reduced j).homology 2) ∧
    ∀ n : ℕ, n ≠ 2 → IsZero ((reduced j).homology n) := by
  obtain ⟨hg,⟨i⟩,hz⟩ := reduced_homology α
  let e := identify (barMap (unit (FreeGroup α)))
  exact ⟨hg,⟨i ≪≫ homologyMapIso e 2⟩,fun n hn => (hz n hn).of_iso (homologyMapIso e.symm n)⟩

theorem smaller_acyclic {α : Type} [Finite α] [Group.FG G] {m : FreeGroup α →* G}
    (h : Stages m) (n : ℕ) : IsZero ((reduced (meridians h)).homology n) :=
  (smaller_cone (onto_full h) (image h).subtype_injective (link_meridian h) n).of_iso
    (homologyMapIso (identify _).symm n)

theorem quadratic_part (α : Type) [Finite α] [Nontrivial α] :
    let A := Surface.second ℤ (P α)
    IsAddTorsionFree (Whitehead.Gamma A) ∧
    (∃ i : Whitehead.Gamma A ≃ₗ[ℤ] Whitehead.fixed A, ∀ a : A,
      (i (Whitehead.gamma a)).val = Whitehead.square a) ∧
    Whitehead.Large A ∧ Whitehead.Large (Whitehead.Gamma A) := by
  let _ := second_torsionFree (e := MonoidHom.id (P α)) Function.injective_id (trivial (P α))
  have h := Whitehead.second_and_gamma α
  exact ⟨h.1,⟨Whitehead.iso _,fun a => Whitehead.iso_gamma a⟩,h.2⟩

end Parafree.Pro.Homology.Orr
