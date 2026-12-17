module

public import Parafree.AffineStep
import Lean.Elab.Tactic.Omega

/-!
# Extension over finitely generated subgroups by induction on the number of characters
-/

@[expose] public section

namespace Parafree.Almost

universe u v w z b
open MulAction

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {F : Type b} [Group F] {π : F →* G} {K : Type u} [Group K] {q : K →* G}

variable {I : Type w} [MulAction G I] {Z : Type z} {W : World G V I Z}
  {H : Subgroup G} {C : ActionLift π V}


open Cuts

theorem extend_fg [Finite Z] (W : World G V I Z) (C : ActionLift π V)
    (hf : NoFiniteSubgroups G) (hr : ResiduallyP G 2) (hπ : Function.Surjective π)
    (n : ℕ) (K : Type u) [Group K] [Group.FG K] (q : K →* G)
    (hi : Function.Injective q) (heq : characterCount K 2 = n)
    {H : Subgroup G} (hH : H ≤ q.range) (hs : W.Suitable H)
    {ρ : H →* F} (hρ : C.Solves H.subtype ρ) : Extends C q ρ := by
  induction n using Nat.strong_induction_on generalizing K H with
  | h n ih =>
    by_cases hn : (W.tests q H).Nonempty
    · obtain ⟨A,hA,hW⟩ := W.nested_test q hi hn
      obtain ⟨T,act,hc,he⟩ := Orientation.tree hW (hf.of_injective q hi)
      have hd (v : Orientation hW) := T.characterCount_lt hc he (on_subgroup hr hi)
        Nat.prime_two v (Orientation.no_fixed v)
      refine step W hf hi hπ hW hA T hc he ?_ ?_
      · let v := Orientation.root hW
        obtain ⟨fg,hlt⟩ := hd v
        rw [heq] at hlt
        refine ih _ hlt (stabilizer K v) _ (hi.comp (Subgroup.subtype_injective _))
          rfl ?_ hs hρ
        rintro t ht
        obtain ⟨k,rfl⟩ := hH ht
        exact ⟨⟨k,mem_stabilizer_iff.mpr (root_fixed hW hA.2.1 ht)⟩,rfl⟩
      intro v _
      obtain ⟨fg,hlt⟩ := hd v
      rw [heq] at hlt
      obtain ⟨σ,hσ,_⟩ := ih _ hlt (stabilizer K v) (q.comp (stabilizer K v).subtype)
        (hi.comp (Subgroup.subtype_injective _)) rfl bot_le W.suitable_bot (solves_bot C)
      exact ⟨σ,hσ⟩
    exact extends_no_tests W C hf hi hH hs
      ((Group.fg_iff_subgroup_fg _).mp (Group.fg_range q)) hρ hn

end Parafree.Almost
