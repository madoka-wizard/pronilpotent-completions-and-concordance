module

public import Parafree.TwinColours
import Lean.Elab.Tactic.Omega

/-!
# A finite permutation model that preserves a free-factor orbit
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {X : Type u} [MulAction T.P.B X]


def preserves {B Y : Type u} [Group B] (k : B →* Equiv.Perm Y) (C : Y → Prop) :
    Subgroup B where
  carrier := {b | ∀ y, C (k b y) ↔ C y}
  one_mem' := by intro y;rw [map_one];rfl
  mul_mem' := by
    intro a b ha hb y
    rw [map_mul,Equiv.Perm.mul_apply]
    exact (ha _).trans (hb _)
  inv_mem' := by
    intro a ha y
    have hh := ha ((k a)⁻¹ y)
    rw [Equiv.Perm.inv_def,Equiv.apply_symm_apply] at hh
    rw [map_inv]
    exact hh.symm

def smallRel (F : Set X) (b : T.P.B) (x y : F) := b • x.val = y.val

theorem small_perm (F : Set X) (b : T.P.B) :
    ∃ r : Equiv.Perm (↥F ⊕ ↥F),
      (∀ {x y : F}, T.smallRel F b x y → r (.inl x) = .inl y) ∧
      ∀ C : F → Prop, (∀ a c, T.smallRel F b a c → (C a ↔ C c)) →
        ∀ x, twice C (r x) ↔ twice C x := by
  apply extend_coloured
  · intro x y z h e
    exact Subtype.ext (Eq.trans (Eq.symm h) e)
  intro x y z h e
  have he : b • x.val = b • y.val := Eq.trans h (Eq.symm e)
  exact Subtype.ext (MulAction.injective b he)

theorem pocket (s : Bool) (x : X) (C : X → Prop)
    (hc : ∀ b ∈ T.J s, ∀ z, C (b • z) ↔ C z)
    {A : Set T.P.B} (ha : A.Finite) :
    ∃ (Y : Type u) (_ : Finite Y) (r : Y) (k : T.P.B →* Equiv.Perm Y) (D : Y → Prop),
      (∀ b ∈ A, b • x = x → k b r = r) ∧
      (∀ b ∈ A, D (k b r) ↔ C (b • x)) ∧ T.J s ≤ preserves k D := by
  obtain ⟨F,hF,h⟩ := T.family_tests s x (ha.insert 1)
  have hx := (h 1 (Or.inl rfl)).1
  let _ := hF.to_subtype
  let Y := ↥F ⊕ ↥F
  let r : Y := Sum.inl ⟨x,hx⟩
  let f (z : X) : Y := if hz : z ∈ F then Sum.inl ⟨z,hz⟩ else r
  let E : F → Prop := fun z => C z.val
  choose t ht hc' using fun i => T.small_perm F (T.basis s i)
  let k := T.lift s t
  have hf : f x = r := dif_pos hx
  have hk (i : T.P.X) (z : X) (hz : z ∈ F) (hy : T.basis s i • z ∈ F) :
      k (T.basis s i) (f z) = f (T.basis s i • z) := by
    rw [show k _ = _ from T.lift_basis s t i,show f z = _ from dif_pos hz,
      show f (T.basis s i • z) = _ from dif_pos hy]
    exact ht i rfl
  have he (b) (hb : b ∈ A) : k b r = f (b • x) := by
    rw [← hf]
    exact (h b (Or.inr hb)).2.2 _ f k hk
  refine ⟨Y,inferInstance,r,k,twice E,?_,?_,?_⟩
  · intro b hb e
    rw [he b hb,e,hf]
  · intro b hb
    rw [he b hb,show f (b • x) = _ from dif_pos (h b (Or.inr hb)).2.1]
    rfl
  apply T.generates_j s
  intro i y
  rw [show k _ = _ from T.lift_basis s t (.inl i)]
  refine hc' _ E ?_ y
  intro a c h'
  have hu : T.basis s (.inl i) ∈ T.J s := ⟨IsFreeGroup.of i,rfl⟩
  change C a.val ↔ C c.val
  rw [← show T.basis s (.inl i) • a.val = c.val from h']
  exact (hc _ hu _).symm

end Parafree.Coherence.Twin

end

/-!
## Detecting distinct free-factor orbits in a finite action
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {X : Type u} [MulAction T.P.B X]


def orbit (s : Bool) (x y : X) := ∃ a ∈ T.J s, a • x = y

theorem orbit_invariant (s : Bool) (x : X) (b : T.P.B) (hb : b ∈ T.J s) (z : X) :
    T.orbit s x (b • z) ↔ T.orbit s x z := by
  constructor
  · rintro ⟨a,ha,e⟩
    exact ⟨b⁻¹*a,(T.J s).mul_mem ((T.J s).inv_mem hb) ha,by rw [mul_smul,e,inv_smul_smul]⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨b*a,(T.J s).mul_mem hb ha,mul_smul _ _ _⟩

def fixes {B Y : Type u} [Group B] (k : B →* Equiv.Perm Y) (r : Y) : Subgroup B where
  carrier := {b | k b r = r}
  one_mem' := by rw [Set.mem_ofPred_eq,map_one];rfl
  mul_mem' := by
    intro a b ha hb
    change k (a*b) r = r
    rw [map_mul,Equiv.Perm.mul_apply,show k b r = r from hb]
    exact ha
  inv_mem' := by
    intro a ha
    change k a⁻¹ r = r
    rw [map_inv]
    exact (congrArg (fun y => (k a)⁻¹ y) (show k a r = r from ha)).symm.trans
      (Equiv.symm_apply_apply (k a) r)

theorem distinguish (s : Bool) (x : X) (b g : T.P.B)
    (H : Subgroup T.P.B) (hf : H.FG) (hh : ∀ a ∈ H, a • x = x)
    (hn : ¬T.orbit s (b⁻¹ • x) (g⁻¹ • x)) :
    ∃ (K : Type u) (_ : Group K) (_ : Finite K) (f : T.P.B →* K),
      ∀ a ∈ H, ∀ c ∈ T.J s, f g ≠ f (a*b*c) := by
  obtain ⟨A,hA⟩ := hf
  let C := T.orbit s (b⁻¹ • x)
  obtain ⟨Y,hy,r,k,D,hk,hd,hm⟩ := T.pocket s x C (T.orbit_invariant s _)
    ((A.finite_toSet.insert b⁻¹).insert g⁻¹)
  have he : H ≤ fixes k r := by
    rw [← hA,Subgroup.closure_le]
    intro a ha
    exact hk a (Or.inr (Or.inr ha)) (hh _ (hA ▸ Subgroup.subset_closure ha))
  have hb : D (k b⁻¹ r) :=
    (hd _ (Or.inr (Or.inl rfl))).mpr ⟨1,(T.J s).one_mem,one_smul _ _⟩
  have hg : ¬ D (k g⁻¹ r) := fun h => hn ((hd _ (Or.inl rfl)).mp h)
  refine ⟨Equiv.Perm Y,inferInstance,inferInstance,k,?_⟩
  intro a ha c hc e
  apply hg
  have hx : k a⁻¹ r = r := he (H.inv_mem ha)
  have hu : k g⁻¹ = k (a*b*c)⁻¹ := by rw [map_inv,e,map_inv]
  rw [hu,mul_inv_rev,mul_inv_rev,map_mul,map_mul,Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply,hx]
  exact ((hm ((T.J s).inv_mem hc)) _).mpr hb

end Parafree.Coherence.Twin

end

/-!
## Separating double cosets in a finite quotient of the whole HNN extension
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)


def double (s : Bool) (H : Subgroup T.P.B) (b : T.P.B) : Set T.P.B :=
  {g | ∃ a ∈ H, ∃ c ∈ T.J s, a*b*c = g}

theorem separate (s : Bool) (H : Subgroup T.P.B) (hf : H.FG) (b g : T.P.B)
    (hn : g ∉ T.double s H b) :
    ∃ (K : Type u) (_ : Group K) (_ : Finite K) (f : T.P.B →* K),
      ∀ a ∈ H, ∀ c ∈ T.J s, f g ≠ f (a*b*c) := by
  let x : T.P.B ⧸ H := QuotientGroup.mk 1
  apply T.distinguish s x b g H hf
  · intro a ha
    change QuotientGroup.mk (a*1) = (QuotientGroup.mk (1:T.P.B) : T.P.B ⧸ H)
    rw [eq_comm,QuotientGroup.eq,inv_one,one_mul,mul_one]
    exact ha
  rintro ⟨a,ha,e⟩
  apply hn
  change QuotientGroup.mk (a*(b⁻¹*1)) = (QuotientGroup.mk (g⁻¹*1) : T.P.B ⧸ H) at e
  rw [mul_one,mul_one,QuotientGroup.eq,mul_inv_rev,inv_inv] at e
  refine ⟨_,H.inv_mem e,a⁻¹,(T.J s).inv_mem ha,?_⟩
  rw [mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,mul_assoc g,inv_mul_cancel_right,
    mul_assoc,mul_inv_cancel,mul_one]

theorem separate_group (s : Bool) (H : Subgroup T.P.B) (hf : H.FG) (b g : T.P.B)
    (hn : g ∉ T.double s H b) :
    ∃ (K : Type u) (_ : Group K) (_ : Finite K) (f : G →* K),
      ∀ d ∈ T.double s H b, f (T.P.i g) ≠ f (T.P.i d) := by
  obtain ⟨K,_,_,f,hf⟩ := T.separate s H hf b g hn
  obtain ⟨Z,_,_,q,hq⟩ := T.finite_extension f
  refine ⟨Z,inferInstance,inferInstance,q,?_⟩
  rintro _ ⟨a,ha,c,hc,rfl⟩ e
  exact hf a ha c hc (hq _ _ e)

theorem separate_subgroup (s : Bool) {g : T.P.B} (hn : g ∉ T.J s) :
    ∃ (K : Type u) (_ : Group K) (_ : Finite K) (f : G →* K),
      ∀ d ∈ T.J s, f (T.P.i g) ≠ f (T.P.i d) := by
  have he : T.double s ⊥ 1 = T.J s := by
    ext x
    constructor
    · rintro ⟨a,ha,c,hc,rfl⟩
      rw [Subgroup.mem_bot.mp ha,mul_one,one_mul]
      exact hc
    exact fun hx => ⟨1,Subgroup.one_mem _,x,hx,by rw [one_mul,one_mul]⟩
  rw [← SetLike.mem_coe,← he] at hn
  obtain ⟨K,_,_,f,hf⟩ := T.separate_group s ⊥ Subgroup.FG.bot 1 g hn
  rw [he] at hf
  exact ⟨K,inferInstance,inferInstance,f,hf⟩

end Parafree.Coherence.Twin

end

/-!
## Finite simultaneous refinements of permutation tests
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u v

variable {G : Type u} [Group G]


structure Stage (G : Type u) [Group G] where
  Q : Type u
  [group : Group Q]
  [finite : Finite Q]
  π : G →* Q

attribute [instance] Stage.group Stage.finite

namespace Stage

variable {F H K : Stage G}

def Refines (F H : Stage G) : Prop := ∀ ⦃x y⦄, F.π x = F.π y → H.π x = H.π y
theorem self (F : Stage G) : F.Refines F := fun _ _ e => e
theorem Refines.trans (h : F.Refines H) (k : H.Refines K) : F.Refines K :=
  fun _ _ e => k (h e)

def prod (F H : Stage G) : Stage G where
  Q := F.Q × H.Q
  π := F.π.prod H.π

theorem prod_left (F H : Stage G) : (F.prod H).Refines F :=
  fun _ _ e => congrArg Prod.fst e
theorem prod_right (F H : Stage G) : (F.prod H).Refines H :=
  fun _ _ e => congrArg Prod.snd e

def Eventually (P : Stage G → Prop) : Prop := ∃ H, ∀ F, F.Refines H → P F

variable {P A : Stage G → Prop}

theorem Eventually.always (h : ∀ F, P F) : Eventually P :=
  ⟨{ Q := PUnit.{u+1}, π := 1 },fun F _ => h F⟩

theorem Eventually.get (h : Eventually P) : ∃ F, P F := by
  obtain ⟨H,h⟩ := h
  exact ⟨H,h _ H.self⟩

theorem Eventually.after (H : Stage G) : Eventually (fun F => F.Refines H) :=
  ⟨H,fun _ e => e⟩

theorem Eventually.mono (h : Eventually P) (k : ∀ F, P F → A F) : Eventually A := by
  obtain ⟨H,h⟩ := h
  exact ⟨H,fun F e => k _ (h F e)⟩

theorem Eventually.both (h : Eventually P) (k : Eventually A) :
    Eventually (fun F => P F ∧ A F) := by
  obtain ⟨H,h⟩ := h
  obtain ⟨K,k⟩ := k
  exact ⟨H.prod K,fun F e => ⟨h F (e.trans (H.prod_left K)),k F (e.trans (H.prod_right K))⟩⟩

theorem Eventually.all_set {α : Type v} {I : Set α} (hi : I.Finite)
    {Q : Stage G → α → Prop} (hq : ∀ x ∈ I, Eventually (fun F => Q F x)) :
    Eventually (fun F => ∀ x ∈ I, Q F x) := by
  induction I, hi using Set.Finite.induction_on with
  | empty => exact Eventually.always fun _ _ h => h.elim
  | @insert x s hn hs ih =>
    have hh := (hq x (Or.inl rfl)).both (ih fun y hy => hq y (Or.inr hy))
    apply hh.mono
    rintro F ⟨h,e⟩ y (rfl|hy)
    · exact h
    exact e _ hy

theorem Eventually.all {α : Type v} [Finite α] {Q : Stage G → α → Prop}
    (hq : ∀ x, Eventually fun F => Q F x) : Eventually (fun F => ∀ x, Q F x) :=
  (Eventually.all_set (Q := Q) (Set.finite_univ) (fun x _ => hq x)).mono
    fun _ e x => e _ (Set.mem_univ x)

end Stage

end Parafree.Coherence.Twin

end
