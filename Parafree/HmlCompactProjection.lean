module

public import Parafree.HmlExactCompactFilling

/-!
# The reverse kernel inclusion and a computed ambient for every framed link
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing


open Relations Revised

attribute [local instance] zero_separated zero_compact zero_path

variable {m : ℕ} (L : SphereLink m) (o : Outside L) {k : ℕ} (a : Fin k → Path o o)

theorem compact_projection (h : Subgroup.normalClosure (range (cls ∘ a)) =
    Revised.residual (FundamentalGroup (Outside L) o)) :
    Projects (canonical L o a).edge o := by
  let b := (canonical L o a).edge
  have hb : b = (includeOld (lifted L o a)).comp zeroIn := rfl
  let j := FundamentalGroup.map b o
  have hj : Function.Surjective j := by
    unfold j
    rw [hb,pi_comp]
    exact (Relations.surjective _ _).comp (zero_group L o).2
  obtain ⟨π,hπ⟩ := factors L o a h
  have hm : (reduceGroup (FundamentalGroup (Outside L) o)).ker =
      Revised.residual (FundamentalGroup (Outside L) o) := QuotientGroup.ker_mk' _
  have hn : j.ker = Subgroup.normalClosure (range (cls ∘ a)) := by
    apply le_antisymm
    · rw [h,← hm,← hπ]
      intro g hg
      exact (congrArg π (show j g = 1 from hg)).trans (map_one π)
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact Relations.kills (lifted L o a) i
  have he : KillsExactly j (range (cls ∘ a)) := ⟨hj,hn⟩
  exact he.identify (QuotientGroup.mk'_surjective _) (h.trans hm.symm)

theorem ambient (h : Subgroup.normalClosure (range (cls ∘ a)) =
    Revised.residual (FundamentalGroup (Outside L) o)) :
    letI := body_separated L o a
    Computed (canonical L o a) o := by
  have := body_compact L o a
  have := body_separated L o a
  have := body_path L o a
  exact computed _ (compact_projection L o a h)

theorem compact_model :
    ∃ (k : ℕ) (a : Fin k → Path o o),
      Subgroup.normalClosure (range (cls ∘ a)) = Revised.residual (FundamentalGroup (Outside L) o) ∧
      letI := body_separated L o a
      Computed (canonical L o a) o := by
  obtain ⟨k,a,h⟩ := choose_relations L o
  exact ⟨k,a,h,ambient L o a h⟩

end Slicing

end Parafree.Pro.Homology.Transport

end

