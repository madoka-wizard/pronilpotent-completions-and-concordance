module

public import Parafree.HmlGluing
public import Parafree.HmlUpper
import Lean.Elab.Tactic.Omega

/-!
# The acyclic closure embeds and has vanishing integral homology above degree one
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Acyclic

open Surface CategoryTheory.Limits

variable {α G B : Type} [Finite α] [Group G] [Group B]

omit [Finite α] in
theorem Full.map {j : FreeGroup α →* G} (hj : Full j) (p : G →* B)
    (hp : Function.Surjective p) : Full (p.comp j) := by
  intro b
  obtain ⟨x,rfl⟩ := hp b
  obtain ⟨a,ha⟩ := hj x
  exact ⟨a,congrArg (Abelianization.map p) ha⟩

theorem IsClosure.local_stage {j : FreeGroup α →* B} (h : IsClosure j)
    (S : Finset B) :
    ∃ L : Subgroup B, (∀ x ∈ S, x ∈ L) ∧ Group.FG L ∧ IsParafree L (Nat.card α) := by
  classical
  obtain ⟨u,hu,_⟩ := h.2 _ (ac_core α) (inclusion α)
  obtain ⟨v,hv,_⟩ := universal_core h.1 j
  have h₁ : v.comp u = MonoidHom.id B := (h.2 _ h.1 j).unique
    (by rw [MonoidHom.comp_assoc,hu,hv]) rfl
  let e := (core α).subtype.comp u
  have he : e.comp j = base α := by rw [MonoidHom.comp_assoc,hu]; rfl
  obtain ⟨H,k,hH⟩ := finite_stage (S.image u)
  let _ := (Group.fg_iff_subgroup_fg _).mpr k.fg
  let p := v.comp k.into
  refine ⟨p.range,fun x hx => ?_,inferInstance,?_⟩
  · have hx' : (u x).val ∈ H := hH _ (Finset.mem_image_of_mem u hx)
    exact ⟨⟨_,hx'⟩,DFunLike.congr_fun h₁ x⟩
  · have hj := k.full.map p.rangeRestrict p.rangeRestrict_surjective
    apply hj.parafree (e := e.comp p.range.subtype)
      ((h.embeds e he).comp p.range.subtype_injective)
    intro a
    exact (congrArg e (DFunLike.congr_fun hv a)).trans (DFunLike.congr_fun he a)

theorem IsClosure.integral {j : FreeGroup α →* B} (h : IsClosure j) :
    IntegralHomologyVanishes B := by
  rintro (_|n) hn
  · omega
  apply vanishing_of_local (Surface.trivial (ULift.{0} ℤ) B) n
  intro S
  obtain ⟨L,hl,hf,hp⟩ := h.local_stage S
  exact ⟨L,hl,hp.homology_vanishes _ hn⟩

theorem IsClosure.vanishes_int {j : FreeGroup α →* B} (h : IsClosure j)
    (n : ℕ) (hn : 2 ≤ n) : IsZero (groupHomology (Surface.trivial ℤ B) n) := by
  obtain ⟨e,he,_⟩ := h.2 _ (ac_completion (FreeGroup α)) (base α)
  by_cases ht : 3 ≤ n
  · exact vanishes (h.embeds e he) _ n ht
  have heq : n = 2 := by omega
  subst n
  apply vanishing_of_local (Surface.trivial ℤ B) 1
  intro S
  obtain ⟨L,hl,hf,hp⟩ := h.local_stage S
  exact ⟨L,hl,ModuleCat.isZero_iff_subsingleton.mpr (Central.parafree_zero hp)⟩

/-- Section 6, for every model satisfying the universal property. -/
theorem closure_theorem (α : Type) [Finite α] :
    IsClosure (inclusion α) ∧
    ∀ (B : Type) [Group B] (j : FreeGroup α →* B), IsClosure j →
      (∃ e : B →* P α, e.comp j = base α ∧ Function.Injective e) ∧
        ∀ n : ℕ, 2 ≤ n → IsZero (groupHomology (Surface.trivial ℤ B) n) := by
  refine ⟨isClosure α,fun B _ j h => ?_⟩
  obtain ⟨e,he,_⟩ := h.2 _ (ac_completion (FreeGroup α)) (base α)
  exact ⟨⟨e,he,h.embeds e he⟩,h.vanishes_int⟩

end Parafree.Pro.Homology.Acyclic
