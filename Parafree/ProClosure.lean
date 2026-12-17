module

public import Parafree.ProPrepare
import Lean.Elab.Tactic.Omega

/-!
# The subgroup detected by derivations vanishing on a given subgroup
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w

open Fractions

variable {α G : Type u} [Group G] {Q : Type w} [Group Q] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H N : Subgroup G} {p : ℕ} {e : G →* P α}

theorem cross_one {d : G → D} (h : Cross σ d) : d 1 = 0 := by
  have he := h 1 1
  rw [one_mul,map_one,one_mul] at he
  exact (add_right_cancel ((zero_add (d 1)).trans he)).symm

theorem cross_zero_iff {d : G → D} (h : Cross σ d) (x y : G) :
    d (x⁻¹*y) = 0 ↔ d x = d y := by
  have he := h x (x⁻¹*y)
  rw [mul_inv_cancel_left] at he
  constructor
  · intro hn
    rw [hn,mul_zero,add_zero] at he
    exact he.symm
  intro hn
  rw [hn] at he
  exact (mul_eq_zero.mp (add_left_cancel (he.symm.trans (add_zero (d y)).symm))).resolve_left
    (act_ne_zero σ _)

def VanishesOn (A : Subgroup G) (d : G → D) : Prop := ∀ g ∈ A, d g = 0

def dClosure (σ : G →* D) (A : Subgroup G) : Subgroup G where
  carrier := {g | ∀ d : G → D, Cross σ d → VanishesOn A d → d g = 0}
  one_mem' := fun _ h _ => cross_one h
  mul_mem' {x y} hx hy := fun d h hd => by rw [h,hx d h hd,hy d h hd,mul_zero,add_zero]
  inv_mem' {x} hx := fun d h hd => by
    simpa only [mul_one] using (cross_zero_iff h x 1).mpr ((hx d h hd).trans (cross_one h).symm)

theorem le_closure (σ : G →* D) (A : Subgroup G) : A ≤ dClosure σ A :=
  fun x hx _ _ hd => hd x hx

theorem dClosure_eq {x y : G} {A : Subgroup G} :
    x⁻¹*y ∈ dClosure σ A ↔
      ∀ d : G → D, Cross σ d → VanishesOn A d → d x = d y :=
  ⟨fun h d hd ha => (cross_zero_iff hd _ _).mp (h d hd ha),
    fun h d hd ha => (cross_zero_iff hd _ _).mpr (h d hd ha)⟩

structure RelativeFamily (σ : G →* D) (H : Subgroup G) where
  I : Type (max u v)
  [fin : Finite I]
  val : I → G → D
  mem : ∀ i g, val i g ∈ hull σ ⊤
  cross : ∀ i, Cross σ (val i)
  detects : ∀ x y, (∀ i, val i x = val i y) ↔ x⁻¹*y ∈ H

attribute [instance] RelativeFamily.fin

theorem relative_family [Group.FG G] (σ : G →* D) (A : Subgroup G) :
    Nonempty (RelativeFamily σ (dClosure σ A)) := by
  let K := hull σ ⊤
  let J := {d : G → D // Cross σ d ∧ VanishesOn A d}
  let v (g : G) : J → D := fun j => j.val g
  let u (g : G) : K := ⟨σ g,in_hull (Subgroup.mem_top _)⟩
  have hm (g h : G) : v (g*h) = v g + u g • v h := by
    funext j
    exact j.property.1 g h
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
  intro x y
  rw [dClosure_eq]
  have hw : w x = w y ↔ ∀ d : G → D, Cross σ d → VanishesOn A d → d x = d y := by
    constructor
    · exact fun he d hd ha => congrArg (fun z : V => z.val ⟨d,hd,ha⟩) he
    intro he
    exact Subtype.ext (funext fun j => he j.val j.property.1 j.property.2)
  rw [← hw,← e.repr.injective.eq_iff]
  exact ⟨fun he => Finsupp.ext (fun i => Subtype.ext (he i)),fun he i =>
    by unfold b;rw [he]⟩

def RelativeFamily.join (A : Family σ) (B : RelativeFamily σ H) : Family σ where
  I := A.I ⊕ B.I
  val := Sum.elim A.val B.val
  mem := by rintro (i|i) g;exact A.mem i g;exact B.mem i g
  cross := by rintro (i|i);exact A.cross i;exact B.cross i
  detects := fun x y h => A.detects x y (fun i => h (.inl i))

end Parafree.Pro
