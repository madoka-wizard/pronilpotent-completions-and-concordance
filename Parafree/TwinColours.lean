module

public import Parafree.TwinDrawing
public import Parafree.CyclicIndex
import Lean.Elab.Tactic.Omega

/-!
# Free coordinates in either orientation
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)


abbrev I := IsFreeGroup.Generators T.P.A

instance finiteI : Finite T.I := by
  let _ := (Group.fg_iff_subgroup_fg _).mpr T.P.fgA
  exact finite_free_generators T.P.A

def code (s : Bool) : T.P.B →* FreeGroup T.P.X :=
  T.P.encode.comp (T.coord s).symm.toMonoidHom

def parse (s : Bool) : FreeGroup T.P.X →* T.P.B :=
  (T.coord s).toMonoidHom.comp T.P.decode

theorem code_parse (s : Bool) (x : FreeGroup T.P.X) : T.code s (T.parse s x) = x := by
  change T.P.encode ((T.coord s).symm (T.coord s (T.P.decode x))) = x
  rw [MulEquiv.symm_apply_apply,T.P.encode_decode]

theorem parse_code (s : Bool) (x : T.P.B) : T.parse s (T.code s x) = x := by
  change T.coord s (T.P.decode (T.P.encode ((T.coord s).symm x))) = x
  rw [T.P.decode_encode,MulEquiv.apply_symm_apply]

theorem code_basis (s : Bool) (x : T.P.X) : T.code s (T.basis s x) = FreeGroup.of x := by
  change T.P.encode ((T.coord s).symm (T.coord s (T.P.name x))) = _
  rw [MulEquiv.symm_apply_apply,T.P.encode_name]

theorem parse_of (s : Bool) (x : T.P.X) : T.parse s (FreeGroup.of x) = T.basis s x := by
  rw [← T.code_basis s x,T.parse_code]

theorem code_j (s : Bool) (a : T.P.A) : T.code s (T.j s a) = T.P.leftBasis a := by
  change T.P.encode ((T.coord s).symm (T.coord s a.val)) = _
  rw [MulEquiv.symm_apply_apply,T.P.encode_left]

def lift {Q : Type u} [Group Q] (s : Bool) (f : T.P.X → Q) : T.P.B →* Q :=
  (FreeGroup.lift f).comp (T.code s)

theorem lift_basis {Q : Type u} [Group Q] (s : Bool) (f : T.P.X → Q) (x : T.P.X) :
    T.lift s f (T.basis s x) = f x := by
  rw [lift,MonoidHom.comp_apply,T.code_basis,FreeGroup.lift_apply_of]

theorem lift_ext {Q : Type u} [Group Q] (s : Bool) {f g : T.P.B →* Q}
    (h : ∀ x, f (T.basis s x) = g (T.basis s x)) : f = g := by
  have he : f.comp (T.parse s) = g.comp (T.parse s) := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,T.parse_of,h]
  apply MonoidHom.ext
  intro b
  simpa only [MonoidHom.comp_apply,T.parse_code] using DFunLike.congr_fun he (T.code s b)

theorem generates (s : Bool) (H : Subgroup T.P.B)
    (h : ∀ x, T.basis s x ∈ H) (b : T.P.B) : b ∈ H := by
  let f := T.lift s (fun x => (⟨_,h x⟩ : H))
  have he : H.subtype.comp f = MonoidHom.id T.P.B := by
    apply T.lift_ext s
    intro x
    rw [MonoidHom.comp_apply,show f _ = _ from T.lift_basis s (fun x => (⟨_,h x⟩ : H)) x]
    rfl
  have hh : (f b).val = b := DFunLike.congr_fun he b
  exact hh ▸ (f b).property

theorem generates_j (s : Bool) (H : Subgroup T.P.B)
    (h : ∀ x : T.I, T.basis s (.inl x) ∈ H) : T.J s ≤ H := by
  let f := IsFreeGroup.lift (fun x : T.I => (⟨_,h x⟩ : H))
  have he : H.subtype.comp f = T.j s := by
    apply IsFreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply,show f _ = _ from IsFreeGroup.lift_of (fun x : T.I => (⟨_,h x⟩ : H)) x]
    rfl
  rintro _ ⟨b,rfl⟩
  have hh : (f b).val = T.j s b := DFunLike.congr_fun he b
  exact hh ▸ (f b).property

end Parafree.Coherence.Twin

end

/-!
## Finite quotients of the HNN extension that refine a prescribed base quotient
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {K : Type u} [Group K]


abbrev Probe (K : Type u) [Group K] := (T.P.B →* K) × K

def leftProbe (b : T.P.B) : Equiv.Perm (T.Probe K) where
  toFun x := (x.1,x.1 b * x.2)
  invFun x := (x.1,(x.1 b)⁻¹ * x.2)
  left_inv := by rintro ⟨f,x⟩;dsimp;rw [inv_mul_cancel_left]
  right_inv := by rintro ⟨f,x⟩;dsimp;rw [mul_inv_cancel_left]

def actProbe : T.P.B →* Equiv.Perm (T.Probe K) where
  toFun := T.leftProbe
  map_one' := by
    apply Equiv.ext
    rintro ⟨f,x⟩
    change (f,f 1*x) = (f,x)
    rw [map_one,one_mul]
  map_mul' := by
    intro b c
    apply Equiv.ext
    rintro ⟨f,x⟩
    change (f,f (b*c)*x) = (f,f b*(f c*x))
    rw [map_mul,mul_assoc]

def permProbe : Equiv.Perm (T.Probe K) where
  toFun x := (x.1.comp T.shift.symm.toMonoidHom,x.2)
  invFun x := (x.1.comp T.shift.toMonoidHom,x.2)
  left_inv := by
    rintro ⟨f,x⟩
    refine Prod.ext ?_ rfl
    apply MonoidHom.ext
    intro b
    change f (T.shift.symm (T.shift b)) = f b
    rw [MulEquiv.symm_apply_apply]
  right_inv := by
    rintro ⟨f,x⟩
    refine Prod.ext ?_ rfl
    apply MonoidHom.ext
    intro b
    change f (T.shift (T.shift.symm b)) = f b
    rw [MulEquiv.apply_symm_apply]

theorem probe_rel (a : T.P.A) :
    T.actProbe (T.P.β a) = (T.permProbe : Equiv.Perm (T.Probe K)) *
      T.actProbe a.val * T.permProbe⁻¹ := by
  apply mul_right_cancel (b := (T.permProbe : Equiv.Perm (T.Probe K)))
  rw [inv_mul_cancel_right]
  apply Equiv.ext
  rintro ⟨f,x⟩
  let k := f.comp T.shift.symm.toMonoidHom
  change (k,f (T.shift.symm (T.P.β a))*x) = (k,f a.val*x)
  rw [← T.shift_apply,MulEquiv.symm_apply_apply]

theorem finite_extension [Finite K] (f : T.P.B →* K) :
    ∃ (Z : Type u) (_ : Group Z) (_ : Finite Z) (q : G →* Z),
      ∀ b c, q (T.P.i b) = q (T.P.i c) → f b = f c := by
  let _ : Finite (T.P.B →* K) := finite_hom_of_fg
  obtain ⟨q,_,hq⟩ := T.P.univ (Equiv.Perm (T.Probe K)) T.actProbe T.permProbe T.probe_rel
  refine ⟨_,inferInstance,inferInstance,q,?_⟩
  intro b c he
  rw [hq,hq] at he
  have hh : f b * 1 = f c * 1 :=
    congrArg (fun r : Equiv.Perm (T.Probe K) => (r (f,1)).2) he
  simpa only [mul_one] using hh

end Parafree.Coherence.Twin

end

/-!
## Finite parts of a free action diagram
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {X : Type u} [MulAction T.P.B X]


def Tests (s : Bool) (x : X) (b : T.P.B) (F : Set X) : Prop :=
  x ∈ F ∧ b • x ∈ F ∧
  ∀ (Y : Type u) (f : X → Y) (k : T.P.B →* Equiv.Perm Y),
    (∀ i z, z ∈ F → T.basis s i • z ∈ F → k (T.basis s i) (f z) = f (T.basis s i • z)) →
    k b (f x) = f (b • x)

variable {T} in
theorem Tests.mono {s : Bool} {x : X} {b : T.P.B} {F E : Set X}
    (h : T.Tests s x b F) (he : F ⊆ E) : T.Tests s x b E :=
  ⟨he h.1,he h.2.1,fun Y f k hk => h.2.2 Y f k (fun i z hz hi => hk i z (he hz) (he hi))⟩

def trials (s : Bool) (X : Type u) [MulAction T.P.B X] : Subgroup T.P.B where
  carrier := {b | ∀ x : X, ∃ F, F.Finite ∧ T.Tests s x b F}
  one_mem' := by
    intro x
    refine ⟨{x},Set.finite_singleton _,Set.mem_singleton _,by rw [one_smul];rfl,?_⟩
    intro Y f k _
    rw [map_one,one_smul];rfl
  mul_mem' := by
    intro a b ha hb x
    obtain ⟨F,hF,h⟩ := hb x
    obtain ⟨E,hE,e⟩ := ha (b • x)
    refine ⟨F ∪ E,hF.union hE,Or.inl h.1,?_,?_⟩
    · rw [mul_smul];exact Or.inr e.2.1
    intro Y f k hk
    have h₁ := (h.mono Set.subset_union_left).2.2 Y f k hk
    have h₂ := (e.mono Set.subset_union_right).2.2 Y f k hk
    rw [map_mul,Equiv.Perm.mul_apply,h₁,h₂,mul_smul]
  inv_mem' := by
    intro b hb x
    obtain ⟨F,hF,h⟩ := hb (b⁻¹ • x)
    refine ⟨F,hF,by simpa only [smul_inv_smul] using h.2.1,h.1,?_⟩
    intro Y f k hk
    have h₁ := h.2.2 Y f k hk
    rw [smul_inv_smul] at h₁
    rw [map_inv,← h₁,Equiv.Perm.inv_def,Equiv.symm_apply_apply]

theorem tests (s : Bool) (x : X) (b : T.P.B) : ∃ F, F.Finite ∧ T.Tests s x b F := by
  refine (T.generates s (T.trials s X) ?_ b : ∀ x : X, ∃ F, F.Finite ∧ T.Tests s x b F) x
  intro i y
  let z := T.basis s i • y
  refine ⟨{y,z},(Set.finite_singleton z).insert y,Or.inl rfl,Or.inr rfl,?_⟩
  exact fun _ _ _ hk => hk i y (Or.inl rfl) (Or.inr rfl)

theorem family_tests (s : Bool) (x : X) {A : Set T.P.B} (ha : A.Finite) :
    ∃ F, F.Finite ∧ ∀ b ∈ A, T.Tests s x b F := by
  choose F hf ht using fun b => T.tests s x b
  refine ⟨⋃ b ∈ A, F b,ha.biUnion (fun b _ => hf b),?_⟩
  exact fun b h => (ht b).mono (Set.subset_biUnion_of_mem h)

end Parafree.Coherence.Twin

end

/-!
## Completing a partial permutation while preserving every invariant colour
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {X : Type u}


def twice {X : Type u} (C : X → Prop) : X ⊕ X → Prop := Sum.elim C C

theorem extend_coloured (R : X → X → Prop)
    (fr : ∀ {a b c}, R a b → R a c → b = c)
    (fl : ∀ {a b c}, R a c → R b c → a = b) :
    ∃ r : Equiv.Perm (X ⊕ X), (∀ {x y}, R x y → r (.inl x) = .inl y) ∧
      ∀ C : X → Prop, (∀ a b, R a b → (C a ↔ C b)) →
        ∀ x, twice C (r x) ↔ twice C x := by
  let L (a : X) : X ⊕ X := if h : ∃ b, R a b then .inr h.choose else .inl a
  let B (b : X) : X ⊕ X := if h : ∃ a, R a b then .inl h.choose else .inr b
  let σ : X ⊕ X → X ⊕ X := Sum.elim L B
  have ha {a b} (h : R a b) : σ (.inl a) = .inr b := by
    have hex : ∃ c, R a c := ⟨b,h⟩
    change L a = _
    rw [show L a = .inr hex.choose from dif_pos hex,fr hex.choose_spec h]
  have hb {a b} (h : R a b) : σ (.inr b) = .inl a := by
    have hex : ∃ c, R c b := ⟨a,h⟩
    change B b = _
    rw [show B b = .inl hex.choose from dif_pos hex,fl hex.choose_spec h]
  have hi : Function.Involutive σ := by
    rintro (a|b)
    · by_cases h : ∃ b, R a b
      · rw [ha h.choose_spec,hb h.choose_spec]
      have he : σ (.inl a) = .inl a := dif_neg h
      rw [he,he]
    by_cases h : ∃ a, R a b
    · rw [hb h.choose_spec,ha h.choose_spec]
    have he : σ (.inr b) = .inr b := dif_neg h
    rw [he,he]
  let e : Equiv.Perm (X ⊕ X) := ⟨σ,σ,hi,hi⟩
  refine ⟨e.trans (Equiv.sumComm X X),?_,?_⟩
  · intro x y h
    change Sum.swap (σ (.inl x)) = _
    rw [ha h];rfl
  intro C hc x
  change twice C (Sum.swap (σ x)) ↔ twice C x
  rcases x with a|b
  · by_cases h : ∃ b, R a b
    · rw [ha h.choose_spec]
      exact (hc _ _ h.choose_spec).symm
    rw [show σ (.inl a) = .inl a from dif_neg h]
    rfl
  by_cases h : ∃ a, R a b
  · rw [hb h.choose_spec]
    exact hc _ _ h.choose_spec
  rw [show σ (.inr b) = .inr b from dif_neg h]
  rfl

end Parafree.Coherence.Twin

end
