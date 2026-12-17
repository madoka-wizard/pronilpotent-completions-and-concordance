module

public import Parafree.HmlRelativePerfect
import Lean.Elab.Tactic.Omega

/-!
# Contractible and acyclic systems of equations in the sense of Levine
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Revised

open Acyclic
open scoped commutatorElement

variable {G B C I : Type} [Group G] [Group B]

/-- Projection onto the free variable group before abelianizing it. -/
def dropConstants (C I : Type) : Word C I →* FreeGroup I :=
  evaluate (fun _ => 1) FreeGroup.of

def Contractible (w : I → Word C I) : Prop := ∀ i, dropConstants C I (w i) = 1

theorem Contractible.balanced {w : I → Word C I} (h : Contractible w) : Balanced w := by
  have he : exponent C I = Abelianization.of.comp (dropConstants C I) := by
    apply FreeGroup.ext_hom
    rintro (a|i) <;> simp [exponent,dropConstants]
  intro i
  rw [he,MonoidHom.comp_apply,h i,map_one]

inductive Theory | algebraic | acyclic

def Admissible (t : Theory) (w : I → Word C I) : Prop :=
  match t with
  | .algebraic => Contractible w
  | .acyclic => Balanced w

variable {t : Theory}

theorem Admissible.balanced {w : I → Word C I} (h : Admissible t w) : Balanced w := by
  cases t with
  | algebraic => exact Contractible.balanced h
  | acyclic => exact h

theorem Contractible.admissible {w : I → Word C I} (h : Contractible w) (t : Theory) :
    Admissible t w := by
  cases t
  · exact h
  · exact h.balanced

def Closed (t : Theory) (G : Type) [Group G] : Prop :=
  ∀ {C I : Type} [Finite I] (c : C → G) (w : I → Word C I),
    Admissible t w → ∃! x, Solves c w x

def Universal (t : Theory) (j : G →* B) : Prop :=
  Closed t B ∧ ∀ (T : Type) [Group T], Closed t T → ∀ f : G →* T, ∃! g : B →* T, g.comp j = f

abbrev AlgebraicClosure (j : G →* B) := Universal .algebraic j

theorem acyclic_iff (j : G →* B) : Universal .acyclic j ↔ IsClosure j := Iff.rfl

theorem closed_completion (t : Theory) (G : Type) [Group G] :
    Closed t (Completion G) := fun c w h => ac_completion G c w h.balanced

/-- The extra constraint on the word is obtained by lifting the first
entry of each commutator by a constant letter. -/
theorem contracted_commutators (S : Set G) :
    ⁅(⊤ : Subgroup G),Subgroup.normalClosure S⁆ ≤
      ((dropConstants G S).ker ⊓ (evaluate (id : G → G) (fun _ : S => (1 : G))).ker).map
        (evaluate id (Subtype.val : S → G)) := by
  let f := evaluate id (Subtype.val : S → G)
  let g := evaluate (id : G → G) (fun _ : S => (1 : G))
  have hs : Function.Surjective f :=
    fun a => ⟨FreeGroup.of (Sum.inl a),eval_const _ _ _⟩
  have hn : (g.ker.map f).Normal := Subgroup.Normal.map inferInstance f hs
  have h : Subgroup.normalClosure S ≤ g.ker.map f := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    refine ⟨FreeGroup.of (Sum.inr (⟨x,hx⟩ : S)),?_,?_⟩
    · exact eval_var _ _ _
    · exact eval_var _ _ _
  apply Subgroup.commutator_le.mpr
  intro x _ y hy
  obtain ⟨z,hz,rfl⟩ := h hy
  let a := FreeGroup.of (Sum.inl x : G ⊕ S)
  have he : f a = x := eval_const _ _ _
  refine ⟨⁅a,z⁆,⟨?_,?_⟩,by rw [map_commutatorElement]; exact congrArg (⁅·,f z⁆) he⟩
  · change dropConstants G S ⁅a,z⁆ = 1
    rw [map_commutatorElement,show dropConstants G S a = 1 from eval_const _ _ _]
    simp [commutatorElement_def]
  · change g ⁅a,z⁆ = 1
    rw [map_commutatorElement,show g z = 1 from hz]
    simp [commutatorElement_def]

theorem Closed.kills (ac : Closed t B) {K : Subgroup G}
    (hK : K.IsFinitelyNormallyGenerated) (φ : G →* B)
    (h : K ≤ ⁅(⊤ : Subgroup G),K⁆) : K ≤ φ.ker := by
  obtain ⟨S,hs,rfl⟩ := hK
  let _ : Finite S := hs.to_subtype
  let g := evaluate (id : G → G) (fun _ : S => (1 : G))
  have hw (s : S) : ∃ w : Word G S, dropConstants G S w = 1 ∧ g w = 1 ∧
      evaluate id (Subtype.val : S → G) w = s.val := by
    obtain ⟨w,hw,he⟩ := contracted_commutators S (h (Subgroup.subset_normalClosure s.property))
    exact ⟨w,hw.1,hw.2,he⟩
  choose w hw₁ hw₂ hw₃ using hw
  have sol : Solves id w (Subtype.val : S → G) := fun s => (hw₃ s).symm
  have sol' : Solves id w (fun _ => (1 : G)) := fun s => (hw₂ s).symm
  have he := (ac (φ ∘ id) w (Contractible.admissible hw₁ t)).unique (sol.map φ) (sol'.map φ)
  apply Subgroup.normalClosure_le_normal
  intro x hx
  exact (congrFun he (⟨x,hx⟩ : S)).trans (map_one φ)

theorem Universal.kernel {j : G →* B} (hj : Universal t j)
    [Group.FG G] {m : ℕ} (h : Genus G m) : j.ker = residual G := by
  obtain ⟨f,hf,_⟩ := hj.2 _ (closed_completion t G) (unit G)
  refine le_antisymm ?_ (Closed.kills hj.1 h.finite_normal j h.perfect.ge)
  intro x hx
  rw [← ker_unit,← hf,MonoidHom.mem_ker,MonoidHom.comp_apply,
    show j x = 1 from hx,map_one]

end Parafree.Pro.Homology.Revised
