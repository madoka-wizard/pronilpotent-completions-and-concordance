module

public import Parafree.TwinCover
public import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
public import Parafree.BoundedFragments
public import Parafree.GeneralABCD
import Lean.Elab.Tactic.Omega

/-!
# Extension of an isomorphism of two free factors to an automorphism
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {α : G ≃* G} {U V H D₀ : Subgroup G} {x : G} {Y : Finset G} {m n : ℕ}

theorem Complement.ext {D : Type v} [Group D] (C : Complement U) {f k : G →* D}
    (hu : ∀ a : U, f a.val = k a.val) (hs : ∀ a : C.S, f a.val = k a.val) : f = k := by
  have hg : Generates U ⊤ C.S :=
    ⟨le_top,fun _ _ => Subgroup.mem_top _,fun {J} h h' => (C.generate J h h').ge⟩
  apply MonoidHom.ext
  intro b
  exact hg.eq_law (f := f) (k := k) (fun _ _ _ _ => f.map_mul _ _)
    (fun _ _ _ _ => k.map_mul _ _) (fun x hx => hu ⟨x,hx⟩) (fun x hx => hs ⟨x,hx⟩)
    b (Subgroup.mem_top _)

noncomputable def Complement.basis [IsFreeGroup U] (C : Complement U) :
    FreeGroupBasis (IsFreeGroup.Generators U ⊕ ↥C.S) G := by
  apply FreeGroupBasis.ofUniqueLift _
    (Sum.elim (fun a => (IsFreeGroup.of a : U).val) Subtype.val)
  intro D _ f
  let h : U →* D := IsFreeGroup.lift fun a => f (Sum.inl a)
  obtain ⟨k,hk,hS⟩ := C.extend D h (fun x => f (Sum.inr x))
  refine ⟨k,?_,?_⟩
  · rintro (a|a)
    · exact (hk _).trans (IsFreeGroup.lift_of _ a)
    exact hS _
  intro l hl
  have hu : l.comp U.subtype = h := by
    apply IsFreeGroup.ext_hom
    intro a
    exact (hl (.inl a)).trans (IsFreeGroup.lift_of (fun z => f (Sum.inl z)) a).symm
  exact C.ext (fun a => (DFunLike.congr_fun hu a).trans (hk a).symm)
    (fun a => (hl (.inr a)).trans (hS a).symm)

theorem Complement.eq_size [Group.FG U] [Group.FG V] [IsFreeGroup U] [IsFreeGroup V]
    (C : Complement U) (D : Complement V) (e : U ≃* V) : Nonempty (↥C.S ≃ ↥D.S) := by
  classical
  let _ := finite_free_generators U
  let _ := finite_free_generators V
  let _ := C.finite.to_subtype
  let _ := D.finite.to_subtype
  have hh := Nat.card_congr (Equiv.ofFreeGroupEquiv (C.basis.repr.symm.trans D.basis.repr))
  rw [Nat.card_sum,Nat.card_sum,Nat.card_congr (Equiv.ofIsFreeGroupEquiv e)] at hh
  have he : Nat.card C.S = Nat.card D.S := Nat.add_left_cancel hh
  let _ := Fintype.ofFinite C.S
  let _ := Fintype.ofFinite D.S
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at he
  exact ⟨Fintype.equivOfCardEq he⟩

theorem Complement.automorphism [Group.FG U] [Group.FG V] [IsFreeGroup U] [IsFreeGroup V]
    (C : Complement U) (D : Complement V) (e : U ≃* V) :
    ∃ θ : G ≃* G, ∀ a : U, θ a.val = (e a).val := by
  obtain ⟨w⟩ := C.eq_size D e
  obtain ⟨f,hf,hS⟩ := C.extend G (V.subtype.comp e.toMonoidHom) (fun x => (w x).val)
  obtain ⟨g,hg,hT⟩ := D.extend G (U.subtype.comp e.symm.toMonoidHom) (fun x => (w.symm x).val)
  have he : g.comp f = MonoidHom.id G := by
    apply C.ext
    · intro a
      change g (f a.val) = a.val
      rw [hf]
      exact (hg (e a)).trans (congrArg Subtype.val (e.symm_apply_apply a))
    intro a
    change g (f a.val) = a.val
    rw [hS,hT,w.symm_apply_apply]
  have hi : f.comp g = MonoidHom.id G := by
    apply D.ext
    · intro a
      change f (g a.val) = a.val
      rw [hg]
      exact (hf (e.symm a)).trans (congrArg Subtype.val (e.apply_symm_apply a))
    intro a
    change f (g a.val) = a.val
    rw [hT,hS,w.apply_symm_apply]
  let e' : G ≃* G :=
    { toFun := f
      invFun := g
      left_inv := DFunLike.congr_fun he
      right_inv := DFunLike.congr_fun hi
      map_mul' := map_mul f }
  exact ⟨e',hf⟩

end Parafree.Coherence

/-!
## The two free bases for a symmetric HNN splitting
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

theorem exists_auto : ∃ θ : T.P.B ≃* T.P.B, ∀ a : T.P.A, θ a.val = T.P.β a := by
  let _ := (Group.fg_iff_subgroup_fg _).mpr T.P.fgA
  let _ := Group.fg_range T.P.β
  exact T.P.comp.automorphism T.other (MonoidHom.ofInjective T.P.mono)

def shift := T.exists_auto.choose

theorem shift_apply (a : T.P.A) : T.shift a.val = T.P.β a :=
  T.exists_auto.choose_spec a

def coord (s : Bool) : T.P.B ≃* T.P.B :=
  if s then T.shift else MulEquiv.refl _

def j (s : Bool) : T.P.A →* T.P.B :=
  (T.coord s).toMonoidHom.comp T.P.A.subtype

theorem j_false (a : T.P.A) : T.j false a = a.val := rfl
theorem j_true (a : T.P.A) : T.j true a = T.P.β a := T.shift_apply a

def J (s : Bool) : Subgroup T.P.B := (T.j s).range

theorem J_false : T.J false = T.P.A := by
  ext a
  exact ⟨fun ⟨x,hx⟩ => (show x.val = a from hx) ▸ x.property,fun ha => ⟨⟨a,ha⟩,rfl⟩⟩

theorem J_true : T.J true = T.P.β.range := by
  have he : T.j true = T.P.β := MonoidHom.ext T.j_true
  rw [J,he]

theorem separated (s : Bool) (x b : T.P.B) (hx : x ∈ T.J s)
    (hb : b*x*b⁻¹ ∈ T.J (!s)) : x = 1 := by
  cases s
  · rw [T.J_false] at hx
    change b*x*b⁻¹ ∈ T.J true at hb
    rw [T.J_true] at hb
    obtain ⟨a,ha⟩ := hb
    have e : b⁻¹ * T.P.β a * (b⁻¹)⁻¹ = x := by
      rw [ha,inv_inv]
      simp only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left]
    have h := T.P.separated b⁻¹ a (e.symm ▸ hx)
    rw [h,map_one,mul_one,mul_inv_cancel] at e
    exact e.symm
  rw [T.J_true] at hx
  obtain ⟨a,rfl⟩ := hx
  change b * T.P.β a * b⁻¹ ∈ T.J false at hb
  rw [T.J_false] at hb
  rw [T.P.separated _ _ hb,map_one]

theorem relation (a : T.P.A) :
    T.P.t * T.P.i (T.j false a) * T.P.t⁻¹ = T.P.i (T.j true a) := by
  rw [T.j_true,T.j_false,T.P.rel]

def basis (s : Bool) : T.P.X → T.P.B := T.coord s ∘ T.P.name

theorem basis_inl (s : Bool) (a : IsFreeGroup.Generators T.P.A) :
    T.basis s (.inl a) = T.j s (IsFreeGroup.of a) := rfl

end Parafree.Coherence.Twin

end

/-!
## An index reduction to HNN extensions of two separated free factors
-/

namespace Parafree

open Coherence

universe u

variable {G : Type u} [Group G] {r : ℕ}

theorem IsParafree.twin_cover [Group.FG G] [Nontrivial G] (h : IsParafree G r) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ Nonempty (Twin H) := by
  obtain ⟨H,hn,⟨a,ha⟩,χ,hχ,hf⟩ := h.free_kernel_cover Nat.prime_two
  let _ : H.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a Nat.prime_two.ne_zero)
  have he := Height.of_parafree h Nat.prime_two ha χ hχ
  have hr := Almost.on_subgroup (h.residuallyP 2 Nat.prime_two) H.subtype_injective
  obtain ⟨L,hl,⟨T⟩⟩ := Coherence.twin_cover (Splitting.choose hχ) hr he
  let J := L.map H.subtype
  have hi : J.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite
  let e : L ≃* J := L.equivMapOfInjective _ H.subtype_injective
  let P := T.P
  refine ⟨J,hi,⟨⟨{ P with
    i := e.toMonoidHom.comp P.i, inj := e.injective.comp P.inj, t := e P.t,
    rel := ?_, gen := ?_, univ := ?_ },T.other⟩⟩⟩
  · intro x
    change e P.t * e (P.i x.val) * (e P.t)⁻¹ = e (P.i (P.β x))
    rw [← map_inv,← map_mul,← map_mul,P.rel]
  · intro K ht hK
    have hh : K.comap e.toMonoidHom = ⊤ := P.gen _ ht hK
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := e.surjective x
    exact show y ∈ K.comap e.toMonoidHom from hh.symm ▸ Subgroup.mem_top y
  intro X _ f t h
  obtain ⟨k,hk,hb⟩ := P.univ X f t h
  refine ⟨k.comp e.symm.toMonoidHom,?_,?_⟩
  · change k (e.symm (e P.t)) = t
    rw [e.symm_apply_apply,hk]
  intro b
  change k (e.symm (e (P.i b))) = f b
  rw [e.symm_apply_apply,hb]

theorem IsParafree.conclusion_of_twin_special [Group.FG G] (h : IsParafree G r)
    (hs : ∀ (L : Type u) [Group L], Twin L → VirtuallyCompactSpecial L) :
    Conclusion G := by
  rcases subsingleton_or_nontrivial G with hz|hh
  · let _ : Unique G := ⟨⟨1⟩,fun _ => hz.elim _ _⟩
    let _ : IsFreeGroup G :=
      IsFreeGroup.ofMulEquiv (MulEquiv.ofUnique : FreeGroup (Fin 0) ≃* G)
    exact conclusion_free G
  obtain ⟨H,_,⟨T⟩⟩ := h.twin_cover
  exact h.conclusion_of_special (hs H T).of_finiteIndex

end Parafree
