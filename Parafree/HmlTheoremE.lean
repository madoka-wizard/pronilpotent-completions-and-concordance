module

public import Parafree.HmlClosureGraph
public import Parafree.HmlUpper
import Lean.Elab.Tactic.Omega

/-!
# Theorem E and Corollary E.1, the group and homology assertions
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Revised

open Acyclic CategoryTheory CategoryTheory.Limits
open scoped commutatorElement

variable {G B : Type} [Group G] [Group B] {m : ℕ} {t : Theory}

theorem parafree_pd [Group.FG G] (h : IsParafree G m) (k : Type) [CommRing k] :
    HasProjectiveDimensionLT (Rep.trivial k G k) 3 := by
  rcases subsingleton_or_nontrivial G with hs|hn
  · have : Projective (Rep.trivial k G k) := inferInstance
    exact hasProjectiveDimensionLT_of_ge _ 1 _ (by decide)
  exact pd_of_covers k (h.free_kernel_cover Nat.prime_two) (h.free_kernel_cover Nat.prime_three)

theorem parafree_homology [Group.FG G] (h : IsParafree G m) (n : ℕ) (hn : 2 ≤ n) :
    IsZero (groupHomology (Surface.trivial ℤ G) n) := by
  by_cases hk : 3 ≤ n
  · exact vanishes_of_pd (parafree_pd h ℤ) _ n hk
  have he : n = 2 := by omega
  subst n
  exact ModuleCat.isZero_iff_subsingleton.mpr (Central.parafree_zero h)

/-- Every finite part of either closure lies in a separated stage,
even when the starting group itself is not residually nilpotent. -/
theorem Universal.local [Group.FG G] {j : G →* B} (hj : Universal t j) (h : Genus G m)
    {e : B →* Completion G} (he : e.comp j = unit G) (S : Finset B) :
    ∃ H : Subgroup B, (∀ x ∈ S, x ∈ H) ∧ Group.FG H ∧ IsParafree H m ∧
      Function.Injective (e.comp H.subtype) := by
  classical
  let L := LocalStages.family j
  have ha : Closed t L := Stable.closed (stages_stable j) hj.1
  obtain ⟨u,hu,_⟩ := hj.2 _ ha (LocalStages.inclusion j)
  have heq : L.subtype.comp u = MonoidHom.id B := (hj.2 _ hj.1 j).unique
    (by rw [MonoidHom.comp_assoc,hu]; rfl) rfl
  obtain ⟨H,k,hH⟩ := LocalStages.finite_stage (j := j) (S.image u)
  refine ⟨H,fun x hx => ?_,(Group.fg_iff_subgroup_fg _).mpr k.fg,
    stage_separated h hj.1 (fun a => DFunLike.congr_fun he a) k⟩
  have hh : L.subtype (u x) ∈ H := hH _ (Finset.mem_image_of_mem u hx)
  rwa [show L.subtype (u x) = x from DFunLike.congr_fun heq x] at hh

theorem Universal.embedding [Group.FG G] {j : G →* B} (hj : Universal t j) (h : Genus G m)
    {e : B →* Completion G} (he : e.comp j = unit G) : Function.Injective e := by
  classical
  intro x y heq
  obtain ⟨H,hH,_,_,hi⟩ := hj.local h he {x,y}
  exact congrArg H.subtype (hi (a₁ := ⟨x,hH x (by simp)⟩) (a₂ := ⟨y,hH y (by simp)⟩) heq)

theorem Universal.homology [Group.FG G] {j : G →* B} (hj : Universal t j) (h : Genus G m)
    (n : ℕ) (hn : 2 ≤ n) : IsZero (groupHomology (Surface.trivial ℤ B) n) := by
  obtain ⟨e,he,_⟩ := hj.2 _ (closed_completion t G) (unit G)
  cases n with
  | zero => omega
  | succ n =>
    apply vanishing_of_local (Surface.trivial ℤ B) n
    intro S
    obtain ⟨H,hH,_,hp,_⟩ := hj.local h he S
    exact ⟨H,hH,parafree_homology hp _ hn⟩

/-- All the discrete group assertions of E. The two universal objects exist
and the kernel equality holds for every model, with the original unmarked
hypotheses and with rank zero allowed. -/
theorem theoremE_groups [Group.FG G] (h : Genus G m) :
    IsParafree (red G) m ∧ Group.IsFinitelyPresented (red G) ∧
    HasProjectiveDimensionLT (Rep.trivial ℤ (red G) ℤ) 3 ∧
    (∀ n : ℕ, 2 ≤ n → IsZero (groupHomology (Surface.trivial ℤ (red G)) n)) ∧
    (residual G).IsFinitelyNormallyGenerated ∧ ⁅(⊤ : Subgroup G),residual G⁆ = residual G ∧
    AlgebraicClosure (canonical .algebraic G) ∧ IsClosure (canonical .acyclic G) ∧
    ∀ (D : Type) [Group D] (j : G →* D), AlgebraicClosure j ∨ IsClosure j → j.ker = residual G := by
  refine ⟨h.parafree,presentation_of_parafree h.parafree,parafree_pd h.parafree ℤ,
    parafree_homology h.parafree,h.finite_normal,h.perfect,closure_exists h .algebraic,
    closure_exists h .acyclic,?_⟩
  rintro D _ j (hj|hj)
  · exact Universal.kernel hj h
  · exact Universal.kernel ((acyclic_iff _).mpr hj) h

/-- The embedding and integral homology assertions of E.1 for both closures. -/
theorem corollaryE1_groups (α : Type) [Finite α] (t : Theory) :
    Universal t (canonical t (FreeGroup α)) ∧
    ∀ (B : Type) [Group B] (j : FreeGroup α →* B), Universal t j →
      (∃! e : B →* P α, e.comp j = unit (FreeGroup α) ∧ Function.Injective e) ∧
      ∀ n : ℕ, 2 ≤ n → IsZero (groupHomology (Surface.trivial ℤ B) n) := by
  let _ := Fintype.ofFinite α
  have h : Genus (FreeGroup α) (Fintype.card α) :=
    stage_equiv (FreeGroup.freeGroupCongr (Fintype.equivFin α))
  refine ⟨closure_exists h t,fun B _ j hj => ⟨?_,hj.homology h⟩⟩
  obtain ⟨e,he,hu⟩ := hj.2 _ (closed_completion t (FreeGroup α)) (unit (FreeGroup α))
  exact ⟨e,⟨he,hj.embedding h he⟩,fun v hv => hu v hv.1⟩

end Parafree.Pro.Homology.Revised
