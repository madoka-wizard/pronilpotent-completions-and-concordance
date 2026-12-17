module

public import Parafree.HmlStages
import Lean.Elab.Tactic.Omega

/-!
# Closure under the solutions of all finite acyclic systems
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Acyclic

variable {α C I : Type} [Finite α]

theorem finite_coefficients [Finite I] (c : C → core α) (w : I → Word C I) :
    ∃ (H : Subgroup (P α)) (_ : Good H) (d : C → H),
      ∀ (x : I → P α) i, evaluate (H.subtype ∘ d) x (w i) =
        evaluate ((core α).subtype ∘ c) x (w i) := by
  classical
  let _ := Fintype.ofFinite I
  choose S hS using fun i => finite_letters (w i)
  let t : C ⊕ I → core α := Sum.elim c (fun _ => 1)
  let U := Finset.univ.biUnion S
  obtain ⟨H,h,ht⟩ := finite_stage (U.image t)
  let d : C → H := fun a => if ha : (c a).val ∈ H then ⟨_,ha⟩ else 1
  let r : Word C I →* Word C I := FreeGroup.lift fun v =>
    if (t v).val ∈ H then FreeGroup.of v else 1
  have hr (i : I) : r (w i) = w i := by
    apply hS i r
    intro v hv
    have hu : v ∈ U := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hv⟩
    simp only [r,FreeGroup.lift_apply_of,if_pos (ht _ (Finset.mem_image_of_mem t hu))]
  refine ⟨H,h,d,fun x i => ?_⟩
  have he : evaluate (H.subtype ∘ d) x = (evaluate ((core α).subtype ∘ c) x).comp r := by
    apply FreeGroup.ext_hom
    rintro (a|j)
    · by_cases ha : (c a).val ∈ H <;> simp [r,d,t,ha]
    · simp [r,t]
  rw [he,MonoidHom.comp_apply,hr]

theorem ac_core (α : Type) [Finite α] : IsAC (core α) := by
  intro C I _ c w hw
  obtain ⟨H,h,d,hd⟩ := finite_coefficients c w
  obtain ⟨x,hx,_⟩ := ac_completion (FreeGroup α) (H.subtype ∘ d) w hw
  have ht := h.adjoin d hw hx
  let y : I → core α := fun i =>
    ⟨x i,ht.le_core (Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_range_self i)))⟩
  have hy : Solves c w y := by
    intro i
    apply (core α).subtype_injective
    rw [eval_map,← hd]
    exact hx i
  exact ⟨y,hy,fun z hz => sub_unique (core α).subtype_injective hw hz hy⟩

end Parafree.Pro.Homology.Acyclic
