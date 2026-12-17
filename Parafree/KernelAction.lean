module

public import Parafree.FixedComponents
public import Parafree.AffineApplications
import Lean.Elab.Tactic.Omega

/-!
# Cyclic vertex stabilizers and freeness of the kernel
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

variable {P : System T M} {m : ℕ} {a b g t : G} {x y : M.D}

variable {A : Family M.act} {L : Window P m}

namespace Prepared

variable (R : Prepared L A)

open MulAction

theorem cyclic (hc : CyclicCentralizers G) (v : R.cocycle.Vertex) :
    IsCyclic (stabilizer L.W.char.ker v) := by
  let K := L.W.char.ker
  let S := stabilizer K v
  have hc' : CyclicCentralizers K :=
    hc.of_injective _ (kernelInclusion_injective L.W.char)
  by_cases hn : ∃ g ∈ S, g ≠ 1
  · obtain ⟨g,hg,hg'⟩ := hn
    let C := Subgroup.centralizer ({g} : Set K)
    have hC : IsCyclic C := hc' g hg'
    have hle : S ≤ C := by
      intro h hh
      by_cases hh' : h = 1
      · rw [hh'];exact C.one_mem
      exact Subgroup.mem_centralizer_singleton_iff.mpr (R.fixed_commute hg hh hg' hh').symm
    exact isCyclic_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  have he : S = ⊥ := (Subgroup.eq_bot_iff_forall S).mpr fun g hg =>
    Classical.byContradiction fun h => hn ⟨g,hg,h⟩
  change IsCyclic S
  rw [he]
  infer_instance

include R in
theorem free_kernel [Group.FG G] {r : ℕ} (h : IsParafree G r) :
    IsFreeGroup L.W.char.ker := by
  have : Countable G := countable_fg G
  have : NeZero p := ⟨P.prime.ne_zero⟩
  have hi := kernelInclusion_injective L.W.char
  exact R.cocycle.free (h.noFiniteSubgroups.of_injective _ hi)
    (Almost.on_subgroup (h.residuallyP 2 Nat.prime_two) hi) (R.cyclic h.cyclic_centralizers)

end Prepared

end Parafree.Fractions
