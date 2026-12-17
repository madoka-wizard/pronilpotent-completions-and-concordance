module

public import Parafree.HmlBranches
public import Parafree.HmlSequence
import Lean.Elab.Tactic.Omega

/-!
# Detection and cardinal bounds in all free ranks
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Revised.Branches

open Family Lamp Surface
open scoped commutatorElement

variable {k α : Type} [Field k]

open Cardinal Simultaneous

theorem alphabet_bound (α : Type) [Infinite α] : #(Alphabet α) ≤ #α := by
  have ha := aleph0_le_mk α
  rw [Alphabet,mk_option]
  exact (add_le_add ((mk_list_le_max α).trans (max_le ha le_rfl))
    (one_le_aleph0.trans ha)).trans (Cardinal.add_eq_self ha).le

theorem code_retract (α : Type) [Infinite α] :
    ∃ (e : P (Alphabet α) →* P α) (p : P α →* P (Alphabet α)), Function.LeftInverse p e := by
  obtain ⟨i⟩ : Nonempty (Alphabet α ↪ α) := alphabet_bound α
  obtain ⟨r,hr⟩ := i.injective.hasLeftInverse
  have he : (FreeGroup.map r).comp (FreeGroup.map i) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro x
    simp [hr x]
  exact ⟨_,_,induced_leftInverse (f := FreeGroup.map i) (g := FreeGroup.map r)
    (fun x => DFunLike.congr_fun he x)⟩

/-- Distinguishing two branches requires only one finite prefix. -/
theorem infinite_lower (α : Type) [Infinite α] : #(ℕ → α) ≤ #(second ℤ (P α)) := by
  obtain ⟨i,r,hr⟩ := code_retract α
  obtain ⟨w,f,g,hd⟩ := detected (ZMod 2)
  choose v va vb using fun s : ℕ → α => two_substitute (branch s) (unit (F α) (axis α))
  apply mk_le_of_injective (f := fun s => classes (i.comp (v s)) ℤ w)
  intro s t he
  funext n
  by_contra hn
  refine discriminate hd (i.comp (v s)) (i.comp (v t)) ((test (wordAt s (n+1))).comp r) (n+1)
    ?_ ?_ ?_ ?_ he
  · simp only [MonoidHom.comp_apply,hr _,a,va,test_self]
  · simp only [MonoidHom.comp_apply,hr _,a,va,test_other _ _ _ hn]
  · simp only [MonoidHom.comp_apply,hr _,b,vb,test_axis]
  · simp only [MonoidHom.comp_apply,hr _,b,vb,test_axis]

theorem power_bound (α : Type) [Nontrivial α] : Simultaneous.continuum ≤ #(ℕ → α) := by
  rw [continuum_eq,mk_arrow,lift_id,lift_id,mk_nat]
  exact power_le_power_right (two_le_iff.mpr (exists_pair_ne α))

theorem countable_bound (α : Type) [Countable α] : #(ℕ → α) ≤ Simultaneous.continuum := by
  rw [continuum_eq,mk_arrow,lift_id,lift_id,mk_nat]
  refine (power_le_power_right (mk_le_aleph0.trans (cantor ℵ₀).le)).trans ?_
  rw [← power_mul,aleph0_mul_aleph0]

theorem lower (α : Type) [Nontrivial α] : #(ℕ → α) ≤ #(second ℤ (P α)) := by
  rcases finite_or_infinite α with h|h
  · obtain ⟨i,_,hi,_,_⟩ := integral α
    refine (countable_bound α).trans (le_trans ?_ (mk_le_of_injective hi))
    rw [mk_finsupp_of_infinite']
    exact le_max_left _ _
  · exact infinite_lower α

theorem free_cardinal (α : Type) [Infinite α] : #(FreeGroup α) ≤ #α := by
  classical
  have ha := aleph0_le_mk α
  apply (mk_le_of_injective (FreeGroup.toWord_injective (α := α))).trans
  exact (mk_list_le_max _).trans (max_le ha (mk_times ha le_rfl (mk_le_aleph0.trans ha)))

theorem completion_size_le (α : Type) [Nontrivial α] : #(P α) ≤ #(ℕ → α) := by
  rcases finite_or_infinite α with h|h
  · exact (completion_bound α).trans (power_bound α)
  have hc (i : ℕ) : Nonempty (Stage (FreeGroup α) i ↪ α) :=
    (mk_le_of_surjective (QuotientGroup.mk'_surjective (lowerCentral (FreeGroup α) i))).trans
      (free_cardinal α)
  let f := fun x : P α => fun i => (hc i).some (proj _ i x)
  exact mk_le_of_injective (f := f) fun _ _ he => coord_ext fun i =>
    (hc i).some.injective (congrFun he i)

theorem at_most (α : Type) (c : Cardinal) (hc : ℵ₀ ≤ c) (h : #(P α) ≤ c) :
    #(second ℤ (P α)) ≤ c := by
  let M := trivial ℤ (P α)
  have hs : Function.Surjective ((groupHomology.H2π M) : _ → _) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  refine (mk_le_of_surjective hs).trans ?_
  refine (mk_subtype_le (fun x => x ∈ groupHomology.cycles₂ M)).trans ?_
  exact finsupp_bound (mk_times hc h h) (mk_int.le.trans hc)

theorem size (α : Type) [Nontrivial α] :
    #(second ℤ (P α)) = #(ℕ → α) ∧ #(P α) = #(ℕ → α) := by
  have h := completion_size_le α
  have h₀ := power_bound α
  have hl := lower α
  have hm : #(ℕ → α) ≤ max ℵ₀ #(P α) :=
    hl.trans (at_most α _ (le_max_left _ _) (le_max_right _ _))
  have hi : ℵ₀ < #(ℕ → α) := lt_of_lt_of_le uncountable h₀
  exact ⟨le_antisymm (at_most α _ hi.le h) hl,
    le_antisymm h ((le_max_iff.mp hm).resolve_left hi.not_ge)⟩

end Parafree.Pro.Homology.Revised.Branches
