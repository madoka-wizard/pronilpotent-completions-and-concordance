module

public import Parafree.Retract
public import Parafree.CyclicIndex
import Lean.Elab.Tactic.Omega

/-!
# Strict descent of the number of characters at a vertex
-/

@[expose] public section

namespace Parafree

universe u v

open MulAction

variable {G : Type u} [Group G] {V : Type v} [MulAction G V] {p : ℕ}

noncomputable def characterCount (G : Type u) [Group G] (p : ℕ) := Nat.card (G →* Cp p)

theorem ResiduallyP.characterCount_lt [Group.FG G] (h : ResiduallyP G p) (hp : p.Prime)
    {H : Subgroup G} (r : G →* H) (hr : ∀ x : H, r x.val = x) (hh : H ≠ ⊤) :
    Group.FG H ∧ characterCount H p < characterCount G p := by
  classical
  have hs : Function.Surjective r := fun x => ⟨x.val,hr x⟩
  let _ : Group.FG H := Group.fg_of_surjective hs
  refine ⟨inferInstance,?_⟩
  let f (φ : H →* Cp p) := φ.comp r
  let g (φ : G →* Cp p) := φ.comp H.subtype
  have hg : Function.LeftInverse g f := by
    intro φ
    apply MonoidHom.ext
    intro x
    change φ (r x.val) = φ x
    rw [hr]
  have hn : ¬ Function.Surjective f := by
    intro hf
    apply hh
    apply h.retract_top hp r hr
    exact (hg.rightInverse_of_surjective hf).injective
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : Finite (G →* Cp p) := finite_hom_of_fg
  let _ : Finite (H →* Cp p) := finite_hom_of_fg
  let _ := Fintype.ofFinite (G →* Cp p)
  let _ := Fintype.ofFinite (H →* Cp p)
  rw [characterCount,characterCount,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective f hg.injective hn

theorem RootedTree.characterCount_lt [Group.FG G] (T : RootedTree V) [MulAction G T.Edge]
    (hc : T.Compatible G) (he : ∀ e : T.Edge, stabilizer G e = ⊥)
    (h : ResiduallyP G p) (hp : p.Prime) (w : V) (hn : ¬ ∀ g : G, g • w = w) :
    Group.FG (stabilizer G w) ∧ characterCount (stabilizer G w) p < characterCount G p := by
  obtain ⟨r,hr⟩ := T.retract hc he w
  exact h.characterCount_lt hp r hr (fun e => hn fun g => mem_stabilizer_iff.mp
    (by rw [e]; exact Subgroup.mem_top g))

end Parafree
