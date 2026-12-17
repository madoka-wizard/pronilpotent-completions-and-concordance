module

public import Parafree.SeparateTerms
import Lean.Elab.Tactic.Omega

/-!
# Sets occupying only finitely many classes of a normal subgroup
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {N : Subgroup G} [N.Normal]
  {S U : Set G}

def Few (N : Subgroup G) [N.Normal] (S : Set G) : Prop :=
  (QuotientGroup.mk' N '' S).Finite

theorem same_class (N : Subgroup G) [N.Normal] (g t : G) :
    g*t⁻¹ ∈ N ↔ QuotientGroup.mk' N g = QuotientGroup.mk' N t := by
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' N (g*t⁻¹) = 1 ↔ _
  rw [map_mul,map_inv,mul_inv_eq_one]

namespace Few

theorem empty : Few N ∅ := Set.finite_empty.image _

theorem single (g : G) : Few N {t : G | g*t⁻¹ ∈ N} := by
  apply (Set.finite_singleton (QuotientGroup.mk' N g)).subset
  rintro _ ⟨t,ht,rfl⟩
  exact ((same_class N _ _).mp ht).symm

theorem subset (h : Few N S) (hu : U ⊆ S) : Few N U :=
  Set.Finite.subset h (Set.image_mono hu)

theorem union (h : Few N S) (k : Few N U) : Few N (S ∪ U) := by
  unfold Few
  rw [Set.image_union]
  exact Set.Finite.union h k

theorem right (h : Few N S) (t : G) : Few N ((fun g => g*t) '' S) := by
  let q := QuotientGroup.mk' N
  refine (Set.Finite.image (fun z => z*q t) h).subset ?_
  rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
  exact ⟨q g,⟨g,hg,rfl⟩,(map_mul q _ _).symm⟩

theorem shifts (h : Few N S) (F : Finset G) :
    Few N {g : G | ∃ t ∈ F, g*t⁻¹ ∈ S} := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty,false_and,exists_false,Set.ofPred_false] using
      (empty (N := N))
  | insert t F _ ih =>
    refine ((h.right t).union ih).subset ?_
    rintro g ⟨u,hu,hg⟩
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Or.inl ⟨_,hg,inv_mul_cancel_right _ _⟩
    exact Or.inr ⟨u,hu,hg⟩

theorem reps (h : Few N S) :
    ∃ F : Finset G, (F : Set G) ⊆ S ∧ Apart N F ∧ ∀ g ∈ S, ∃ t ∈ F, g*t⁻¹ ∈ N := by
  classical
  let q := QuotientGroup.mk' N
  let U := q '' S
  let _ : Fintype U := Set.Finite.fintype h
  have he (z : U) : ∃ t ∈ S, q t = z.val := z.property
  choose r hr he' using he
  refine ⟨Finset.univ.image r,?_,?_,?_⟩
  · intro g hg
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hg
    exact hr t
  · intro g hg t ht hh
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ht
    have hab : a = b := Subtype.ext ((he' a).symm.trans (((same_class N _ _).mp hh).trans (he' b)))
    rw [hab]
  intro g hg
  let z : U := ⟨q g,g,hg,rfl⟩
  exact ⟨r z,Finset.mem_image_of_mem _ (Finset.mem_univ _),(same_class N _ _).mpr (he' z).symm⟩

end Few

end Parafree.Fractions
