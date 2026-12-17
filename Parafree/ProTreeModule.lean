module

public import Parafree.ProEval
import Lean.Elab.Tactic.Omega

/-!
# Observation 2 and its application to the local closure over any ground ring
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z b

open Relative
open scoped MonoidAlgebra

variable {G K : Type u} [Group G] [Group K] {i : K →* G} {k : Type b} [CommRing k]
  {H A : Subgroup G}

theorem AffineImage.projective [Countable K] [IsFreeGroup K]
    (k : Type b) [CommRing k] (E : AffineImage i H)
    (hf : NoFiniteSubgroups K) (hr : ResiduallyP K 2) :
    Module.Projective k[K] (Res k i (Rel k H)) := by
  apply Module.Projective.of_lifting_property''
  intro f h
  obtain ⟨b,hb,he,hm⟩ := E.lift hf hr (free_no_fixed k hf _) f h (rd k i H)
    (fun _ _ h => rd_eq k i h) (rd_mul k i H)
  obtain ⟨l,hl⟩ := lift_rd i H b he hm
  refine ⟨l,rd_ext ?_⟩
  intro g
  rw [LinearMap.comp_apply,hl,map_sub,hb,hb,rd_one,sub_zero,LinearMap.id_apply]

open Fractions

theorem Compatible.tree_projective {α : Type u} {p : ℕ} {e : G →* P α} {M : Model G p}
    [Group.FG G] [Nontrivial G] (h : Compatible e M) (H : Subgroup G) :
    ∃ (U : Subgroup G) (_ : U.Normal) (_ : U.FiniteIndex) (χ : U →* Multiplicative ℤ),
      OpenAt p e U ∧ Function.Surjective χ ∧ IsFreeGroup χ.ker ∧
        ∀ (k : Type b) [CommRing k], Module.Projective k[χ.ker]
          (Res k (kernelInclusion χ) (Rel k (dClosure M.act H))) := by
  obtain ⟨U,hu,hf,χ,ho,hs,hK,⟨E⟩⟩ := h.local_image H
  have : Countable G := countable_fg G
  have hi := kernelInclusion_injective χ
  have hr := residual_sub h.injective
  exact ⟨U,hu,hf,χ,ho,hs,hK,fun k _ => E.projective k
    ((noFiniteSubgroups_of_residually_all_primes hr).of_injective _ hi)
    (Almost.on_subgroup (hr 2 Nat.prime_two) hi)⟩

end Parafree.Pro
