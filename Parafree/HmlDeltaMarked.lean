module

public import Parafree.HmlDeltaSequence
public import Parafree.HmlGaugeDifference
public import Parafree.ProNoFixed
public import Parafree.HmlAdicLemmaEight
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Relative projectivity over the group acting on the vertices
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits Relative
open scoped MonoidAlgebra

variable {G X Y : Type} [Group G] [MulAction G X]

variable {p : ℕ} {I V Z : Type} [MulAction G V] [MulAction G I]

theorem module_projective [Countable G] [Finite Z] [Nonempty X]
    (hp : p.Prime) (W : Almost.World G V I Z) (B : Patching.Matching G X V)
    (hf : NoFiniteSubgroups G) (hr : ResiduallyP G p) : Module.Projective ℤ[G] (Mod G X) := by
  apply Module.Projective.of_lifting_property''
  intro f h
  let o := Classical.arbitrary X
  have he (a : G) (x y : X) :
      delta G (a • x) o - delta G (a • y) o = unitVec ℤ a • (delta G x o - delta G y o) := by
    rw [delta_sub,delta_sub,delta_action]
  obtain ⟨b,hb,hb'⟩ := Patching.difference_lift hp W B hf hr (Pro.free_no_fixed ℤ hf _) f h
    (fun x => delta G x o) he
  obtain ⟨l,hl⟩ := delta_lift o b hb'
  refine ⟨l,delta_ext o (fun x => ?_)⟩
  rw [LinearMap.comp_apply,hl,map_sub,hb,hb,delta_self,sub_zero,LinearMap.id_apply]

theorem projective [Countable G] [Finite Z] [Nonempty X]
    (hp : p.Prime) (W : Almost.World G V I Z) (B : Patching.Matching G X V)
    (hf : NoFiniteSubgroups G) (hr : ResiduallyP G p) : Projective (D G X) := by
  have h := (Bounds.module_projective_iff_rep ℤ G _).mp (module_projective hp W B hf hr)
  exact Projective.of_iso (Rep.unitIso (D G X)).symm h

theorem restrict (X : Type) [MulAction G X] {K : Type} [Group K] (e : K →* G) :
    let _ := MulAction.compHom X e
    Rep.res e (D G X) = D K X := rfl

end Parafree.Adic.Delta

end

/-!
## Passage from Lemma 8.1 to projectivity over the character kernel
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits MulAction Fractions

variable {G F X : Type} [Group G] [Group F] [MulAction G X] {e : G →* F} {p : ℕ}

/-- A copy of the large centralizers and any number of free orbits. -/
structure Marked (G X : Type) [Group G] [MulAction G X] where
  mark : Large G → X
  inj : Function.Injective mark
  move : ∀ (g : G) a, mark (g • a) = g • mark a
  free : ∀ x ∉ Set.range mark, ∀ g : G, g • x = x → g = 1

variable {T : Tower G} {M : Model G p} {P : System T M} {m : ℕ}
  {A : Family M.act} {L : Window P m}

theorem matched (h : Rigid G) (R : Prepared L A) (B : Marked G X) :
    let _ := MulAction.compHom X (kernelInclusion L.W.char)
    Nonempty (Patching.Matching L.W.char.ker X R.cocycle.Vertex) := by
  let i := kernelInclusion L.W.char
  let _ := MulAction.compHom X i
  obtain ⟨j,hj,_,_,hm,hc⟩ := lemma81 h R
  exact ⟨⟨Large G,B.mark,j,B.inj,hj,fun a C => i a • C,
    fun a C => B.move (i a) C,hm,fun x hx a ha =>
      kernelInclusion_injective _ ((B.free _ hx (i a) ha).trans (map_one _).symm),hc⟩⟩

theorem at_kernel [Countable G] [Nonempty X] (h : Rigid G) (R : Prepared L A)
    (hr : ResiduallyP G p) (B : Marked G X) :
    Projective (Rep.res (kernelInclusion L.W.char) (D G X)) := by
  let _ : Fact p.Prime := ⟨P.prime⟩
  let i := kernelInclusion L.W.char
  have hi := kernelInclusion_injective L.W.char
  let _ := MulAction.compHom X i
  obtain ⟨E⟩ := matched h R B
  exact projective P.prime R.cocycle.world E (h.tf.of_injective _ hi)
    (Almost.on_subgroup hr hi)

theorem residual [Tests F] [FreeTests p F] (hp : p.Prime) (he : Function.Injective e) :
    ResiduallyP G p := by
  intro x hx
  obtain ⟨Q,hQ,hf,ht,f,_,h⟩ := small_residual he hp hx
  exact ⟨Q,hQ,hf,ht,f,h⟩

end Parafree.Adic.Delta

end
