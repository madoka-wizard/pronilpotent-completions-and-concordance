module

public import Parafree.HmlEquations
import Lean.Elab.Tactic.Omega

/-!
# Acyclically closed groups kill the image of a relatively perfect finite system
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Acyclic

open scoped commutatorElement

variable {E B : Type} [Group E] [Group B]

/-- Every commutator with a normally generated element is a word which both
has zero exponent sums and becomes trivial when the variables are set to one. -/
theorem comm_words (S : Set E) :
    ⁅(⊤ : Subgroup E),Subgroup.normalClosure S⁆ ≤
      ((exponent E S).ker ⊓ (evaluate (id : E → E) (fun _ : S => (1 : E))).ker).map
        (evaluate id (Subtype.val : S → E)) := by
  let f := evaluate id (Subtype.val : S → E)
  let g := evaluate (id : E → E) (fun _ : S => (1 : E))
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
  obtain ⟨u,rfl⟩ := hs x
  refine ⟨⁅u,z⁆,⟨?_,?_⟩,map_commutatorElement _ _ _⟩
  · change exponent E S ⁅u,z⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  · change g ⁅u,z⁆ = 1
    rw [map_commutatorElement,show g z = 1 from hz]
    simp [commutatorElement_def]

theorem kills_image (ac : IsAC B) {K : Subgroup E} (hK : K.IsFinitelyNormallyGenerated)
    (φ : E →* B) (h : K ≤ ⁅(⊤ : Subgroup E),K⁆ ⊔ φ.ker) : K ≤ φ.ker := by
  obtain ⟨S,hs,rfl⟩ := hK
  let _ : Finite S := hs.to_subtype
  let f := evaluate id (Subtype.val : S → E)
  let g := evaluate (id : E → E) (fun _ : S => (1 : E))
  let D := (exponent E S).ker ⊓ g.ker
  have hh : Subgroup.normalClosure S ≤ (D.map f ⊔ φ.ker) :=
    h.trans (sup_le_sup_right (comm_words S) _)
  rw [← Subgroup.comap_map_eq] at hh
  have hw (s : S) : ∃ w : Word E S, exponent E S w = 1 ∧ g w = 1 ∧ φ (f w) = φ s.val := by
    obtain ⟨x,hx,hx'⟩ := hh (Subgroup.subset_normalClosure s.property)
    obtain ⟨w,hw,rfl⟩ := hx
    exact ⟨w,hw.1,hw.2,hx'⟩
  choose w hw₁ hw₂ hw₃ using hw
  have sol : Solves (φ : E → B) w (φ ∘ (Subtype.val : S → E)) := by
    intro s
    exact (hw₃ s).symm.trans (eval_map φ id _ _)
  have sol' : Solves (φ : E → B) w (fun _ => 1) := by
    intro s
    have hu := eval_map φ id (fun _ : S => (1 : E)) (w s)
    change φ (g (w s)) = evaluate (φ : E → B) (φ ∘ fun _ : S => (1 : E)) (w s) at hu
    rw [hw₂,map_one,show (φ ∘ fun _ : S => (1 : E)) = fun _ => 1 by
      funext a; exact map_one φ] at hu
    exact hu
  have hu := (ac (φ : E → B) w hw₁).unique sol sol'
  exact Subgroup.normalClosure_le_normal fun x hx => congrFun hu (⟨x,hx⟩ : S)

theorem central_modulo (K : Subgroup E) [K.Normal] (φ : E →* B) :
    let N := ⁅(⊤ : Subgroup E),K⁆ ⊔ φ.ker
    ∀ x ∈ K, QuotientGroup.mk' N x ∈ Subgroup.center (E ⧸ N) := by
  intro N x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective N y
  rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact (le_sup_left (b := φ.ker)) (Subgroup.commutator_mem_commutator (Subgroup.mem_top z) hx)

end Parafree.Pro.Homology.Acyclic
