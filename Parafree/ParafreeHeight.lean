module

public import Parafree.HeightCriterion
public import Parafree.KernelAction
import Lean.Elab.Tactic.Omega

/-!
# Height obstruction in every normal p-power cover
-/

@[expose] public section

namespace Parafree.Height

universe u v

open Fractions

variable {G : Type u} [Group G] {Q : Type u} [Group Q] {p r : ℕ}
    {χ : G →* Multiplicative ℤ} {b t x y : G}
    {M : Type v} [Group M] {ι : M →* G}

theorem of_parafree [Group.FG G] [Nontrivial G] (h : IsParafree G r)
    (hp : p.Prime) {H : Subgroup G} [H.Normal] {i : ℕ} (hi : H.index = p^i)
    (ψ : H →* Multiplicative ℤ) (hs : Function.Surjective ψ) :
    Restricted ψ := by
  obtain ⟨t,ht⟩ := hs (Multiplicative.ofAdd 1)
  have ht' : ψ t ≠ 1 := by
    rw [ht]
    exact fun h => (one_ne_zero : (1:ℤ) ≠ 0) (congrArg Multiplicative.toAdd h)
  exact restricted hp (Almost.on_subgroup (h.residuallyP p hp) H.subtype_injective)
    (h.countsPLifts_normal hp H hi) (Nat.add_pos_left Nat.one_pos _)
    (CyclicCentralizers.of_injective h.cyclic_centralizers H.subtype H.subtype_injective) ht'

end Parafree.Height
