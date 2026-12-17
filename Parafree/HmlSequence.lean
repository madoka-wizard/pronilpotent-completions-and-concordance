module

public import Parafree.HmlQuotient
public import Parafree.HmlUpper
import Lean.Elab.Tactic.Omega

/-!
# The integral exact sequence with both sums indexed by binary sequences
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Simultaneous

open Cardinal Family Surface

variable {A : Type} [AddCommGroup A]

/-- Short exactness in the category of abelian groups. -/
def Sequence (A : Type) [AddCommGroup A] : Prop :=
  ∃ (i : (Bits →₀ ℤ) →ₗ[ℤ] A) (q : A →ₗ[ℤ] (Bits →₀ ℚ)),
    Function.Injective i ∧ Function.Exact i q ∧ Function.Surjective q

theorem of_sparse [IsAddTorsionFree A] (ha : #A ≤ continuum) {z : Bits → A}
    (hz : Sparse z) : Sequence A := by
  obtain ⟨J,d,r,hJ,hr,hrJ,hd⟩ := schedule ha
  obtain ⟨w,hw⟩ := hz.recursion J d
  let i := inclusion w J
  have hud : UniqueDivision (A ⧸ i.range) := by
    apply unique_of_primes
    intro p hp
    exact quotient_prime i hp (hw.pure_prime hp) (hw.full_prime hd hp)
  have hc : #(A ⧸ i.range) = continuum :=
    le_antisymm ((mk_le_of_surjective i.range.mkQ_surjective).trans ha)
      (index_size.ge.trans (mk_le_of_injective (hw.reserved r hr hrJ)))
  obtain ⟨e⟩ := quotient_equiv hud hc
  obtain ⟨g⟩ := Cardinal.eq.mp (show #Bits = #J from hJ.symm)
  let t : (Bits →₀ ℤ) ≃ₗ[ℤ] (J →₀ ℤ) := Finsupp.domLCongr g
  refine ⟨i.comp t.toLinearMap,e.toLinearMap.comp i.range.mkQ,hw.injective.comp t.injective,
    ?_,e.surjective.comp i.range.mkQ_surjective⟩
  intro x
  change e (i.range.mkQ x) = 0 ↔ ∃ y, i (t y) = x
  rw [EmbeddingLike.map_eq_zero_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨y,hy⟩ => ⟨t.symm y,by rw [t.apply_symm_apply,hy]⟩,
    fun ⟨y,hy⟩ => ⟨t y,hy⟩⟩

/-- The asserted exact sequence. In fact countable free rank suffices. -/
theorem integral (α : Type) [Countable α] [Nontrivial α] :
    Sequence (second ℤ (P α)) := by
  have : IsAddTorsionFree (second ℤ (P α)) :=
    second_torsionFree (e := MonoidHom.id (P α)) Function.injective_id (Surface.trivial ℤ _)
  obtain ⟨z,hz⟩ := all_primes_int α
  apply of_sparse (second_bound α) (z := z)
  intro p hp t
  exact (hz p hp t).mono (fun _ hs => mem_mult.mp hs)

end Parafree.Pro.Homology.Simultaneous
