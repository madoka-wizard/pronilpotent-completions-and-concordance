module

public import Parafree.LimitCross
import Lean.Elab.Tactic.Omega

/-!
# Finitely many rational coordinates for the separating derivation
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G}


/-- Only the coordinates of the derivative are needed. Their entries lie
in the division closure of the group, even if the ambient model is larger. -/
structure Family (σ : G →* D) where
  I : Type (max u v)
  [fin : Finite I]
  val : I → G → D
  mem : ∀ i g, val i g ∈ hull σ ⊤
  cross : ∀ i, Cross σ (val i)
  detects : ∀ x y, (∀ i, val i y = (σ y-1)*(σ x-1)⁻¹*val i x) → Commute x y

attribute [instance] Family.fin

theorem finite_family [Group.FG G] (σ : G →* D)
    (hs : ∀ x y, ¬ Commute x y → Detects σ x y) : Nonempty (Family σ) := by
  let K := hull σ ⊤
  let J := {d : G → D // Cross σ d}
  let v (g : G) : J → D := fun j => j.val g
  let u (g : G) : K := ⟨σ g,in_hull (Subgroup.mem_top _)⟩
  have hm (g h : G) : v (g*h) = v g + u g • v h := by
    funext j
    exact j.property g h
  let V := Submodule.span K (Set.range v)
  have hv (g) : v g ∈ V := Submodule.subset_span ⟨g,rfl⟩
  have hfg : Module.Finite K V := by
    obtain ⟨S,hS,hf⟩ := Monoid.fg_iff.mp
      (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
    let P := Submodule.span K (v '' S)
    have he : V = P := by
      refine le_antisymm (Submodule.span_le.mpr ?_)
        (Submodule.span_mono (Set.image_subset_range _ _))
      rintro _ ⟨g,rfl⟩
      have hg : g ∈ Submonoid.closure S := by rw [hS];exact Submonoid.mem_top g
      induction hg using Submonoid.closure_induction with
      | mem x hx => exact Submodule.subset_span ⟨_,hx,rfl⟩
      | one =>
        have ho : v 1 = 0 := by
          have e := hm 1 1
          have he : u 1 = 1 := Subtype.ext (map_one σ)
          rw [one_mul,he,one_smul] at e
          exact (add_right_cancel ((zero_add (v 1)).trans e)).symm
        rw [ho];exact P.zero_mem
      | mul _ _ _ _ ih ih' => rw [hm];exact P.add_mem ih (P.smul_mem _ ih')
    rw [he]
    exact Module.Finite.of_fg (Submodule.fg_span (hf.image _))
  let w (g : G) : V := ⟨_,hv g⟩
  let e := Module.Basis.ofVectorSpace K V
  let b (i : Module.Basis.ofVectorSpaceIndex K V) (g : G) : D := (e.repr (w g) i).val
  refine ⟨⟨_,b,fun i g => (e.repr (w g) i).property,?_,?_⟩⟩
  · intro i g h
    have e' : w (g*h) = w g + u g • w h := Subtype.ext (hm g h)
    unfold b
    rw [e',map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply]
    rfl
  intro x y heq
  let a := (u y-1)*(u x-1)⁻¹
  have he : w y = a • w x := by
    apply e.repr.injective
    rw [map_smul]
    apply Finsupp.ext
    intro i
    rw [Finsupp.smul_apply]
    exact Subtype.ext (heq i)
  by_contra hn
  obtain ⟨d,hd,hne⟩ := hs x y hn
  exact hne (congrArg (fun z : V => z.val ⟨d,hd⟩) he)

theorem Tower.family [Group.FG G] [Nontrivial G] {r p : ℕ} (T : Tower G) (hp : p.Prime)
    (h : IsParafree G r) (ht : T.H = pSeries G p) (L : T.stages hp) :
    Nonempty (Family (T.limitModel hp L).act) :=
  finite_family _ fun _ _ hn => T.detects hp h ht L hn

end Parafree.Fractions
