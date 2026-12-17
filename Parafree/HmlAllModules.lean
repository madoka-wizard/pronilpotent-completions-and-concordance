module

public import Parafree.HmlSmallModule
import Lean.Elab.Tactic.Omega

/-!
# A natural comparison on arbitrary modules inflated from a finite p-group
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cover

open CategoryTheory Finsupp Family groupHomology

variable {α Q : Type} [Group Q] [Finite Q] [Finite α] [Nontrivial α]
    {p : ℕ} [Fact p.Prime] (hp : IsPGroup p Q) (π : P α →* Q)

include hp in
/-- The basis construction extends from finite modules to modules of any
cardinality in the chosen universe. Naturality is Cover.commute. -/
theorem all_modules (e : ℕ) (he : 1 ≤ e) :
    let R := ZMod (p^e)
    let T := Cover.functor π R 2
    let _ := homology_additive R (P α) 2
    ∃ z : Bits → T.obj (regular R Q), ∀ M : Rep.{0} R Q,
      Function.Bijective (compare T z (M := M)) := by
  let R := ZMod (p^e)
  let T := Cover.functor π R 2
  let _ := homology_additive R (P α) 2
  let _ : NeZero (p^e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨z,hz⟩ := finite_comparison hp π e he
  refine ⟨z,fun M => ⟨?_,?_⟩⟩
  · intro x y heq
    obtain ⟨U,f,w,hu,hf,hw⟩ := finite_chains M (x-y)
    have hm' : Mono (Rep.resMap π f) :=
      (Rep.mono_iff_injective _).mpr ((Rep.mono_iff_injective f).mp hf)
    have hm : Mono (T.map f) :=
      mono_second (e := MonoidHom.id (P α)) Function.injective_id (Rep.resMap π f)
    have hw' : push f w = x-y := hw
    have hc : compare T z w = 0 := by
      apply (ModuleCat.mono_iff_injective _).mp hm
      rw [commute,hw',map_sub,heq,sub_self,map_zero]
    have h₀ : w = 0 := (hz U hu).1 (hc.trans (map_zero _).symm)
    exact sub_eq_zero.mp (hw'.symm.trans (h₀ ▸ map_zero _))
  · intro x
    obtain ⟨U,f,y,hu,_,hy⟩ := supported₂ π M x
    obtain ⟨w,hw⟩ := (hz U hu).2 y
    refine ⟨push f w,?_⟩
    rw [← commute,hw]
    exact hy

end Parafree.Pro.Homology.Cover
