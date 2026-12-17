module

public import Parafree.HmlOrbitBundle
public import Mathlib.Data.Fintype.Card
public import Parafree.LocalHyperbolic
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Characters on an edge intersection with triangular restrictions
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Dehn.Extension Factor
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

/-- A character on the edge intersection can be continued to J while
killing all its strictly earlier translates. -/
def Triangular (t : G) (J W : Subgroup G) : Prop :=
  ∀ φ : W →* Cp 2, ∃ d : G → Cp 2, Law J d ∧
    (∀ x : W, d x.val = φ x) ∧ ∀ x ∈ W, ∀ n : ℕ, 0 < n → d ((t^n)⁻¹*x*t^n) = 1

theorem triangular (χ : T.Character) :
    ∃ F : Stage G, ∀ J : Subgroup G, J ≤ F.π.ker → J ≤ χ.val.ker →
      Triangular T.P.t J (T.rightGroup ⊓ J) := by
  obtain ⟨F,hF⟩ := T.half_extension
  refine ⟨F,?_⟩
  intro J hj hχ φ
  obtain ⟨f,hf,hf'⟩ := hF J hj (MulEquiv.ulift.symm.toMonoidHom.comp φ)
  obtain ⟨k,hr,ht,hb,hp⟩ := χ.global hχ f hf
  refine ⟨fun g => ((k g).left (start J)).down,?_,?_,?_⟩
  · intro x hx y hy
    exact congrArg ULift.down (lift_law hr x hx y hy)
  · rintro ⟨x,hx,hx'⟩
    obtain ⟨b,hb',rfl⟩ := Subgroup.mem_map.mp hx
    exact congrArg ULift.down ((hb b).trans (hf' b hb' ⟨Subgroup.mem_map.mpr ⟨b,hb',rfl⟩,hx'⟩))
  intro x hx n hn
  obtain ⟨b,_,rfl⟩ := Subgroup.mem_map.mp hx.1
  have hh : 0 < χ.degree (T.P.t ^ n • start J) := by
    rw [χ.degree_smul hχ,χ.degree_start hχ,map_pow,toAdd_pow,χ.stable,
      nsmul_eq_mul,mul_one,add_zero]
    omega
  suffices he : (k ((T.P.t^n)⁻¹*T.P.i b*T.P.t^n)).left (start J) = 1 from congrArg ULift.down he
  rw [map_mul,map_mul,map_inv,map_pow,ht,T.tip_pow,flat_inv]
  change 1 * (k (T.P.i b)).left (((T.P.t^n)⁻¹)⁻¹ • start J) * 1 = 1
  rw [inv_inv,hp _ _ hh,one_mul,one_mul]

end Parafree.Coherence.Twin

end

/-!
## Finite windows for testing characters on finitely many elements
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u v

variable {G : Type u} [Group G] {t : G} {J W : Subgroup G}

abbrev cy (t : G) (n : ℤ) := MulAut.conj (t^n)

theorem cy_add (t x : G) (i j : ℤ) : cy t (i+j) x = cy t i (cy t j x) := by
  simp only [cy,zpow_add,map_mul,MulAut.mul_apply]

theorem cy_zero (t x : G) : cy t 0 x = x := by rw [cy,zpow_zero,map_one];rfl

theorem cy_neg (t x : G) (n : ℕ) :
    cy t (-(n : ℤ)) x = (t^n)⁻¹*x*t^n := by
  change t^(-(n : ℤ))*x*(t^(-(n : ℤ)))⁻¹ = _
  rw [zpow_neg,zpow_natCast,inv_inv]

structure OrbitGen (t : G) (J : Subgroup G) (Y : Set G) : Prop where
  normal : ∀ i : ℤ, ∀ x ∈ J, cy t i x ∈ J
  finite : Y.Finite
  subset : Y ⊆ J
  generate : ∀ L : Subgroup G, (∀ i : ℤ, ∀ y ∈ Y, cy t i y ∈ L) → J ≤ L

variable {Y : Set G}

def TestAt (t : G) (J : Subgroup G) (Y : Set G) (x : G) (n : ℕ) : Prop :=
  ∀ d e : G → Cp 2, Law J d → Law J e →
    (∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ n → ∀ y ∈ Y, d (cy t i y) = e (cy t i y)) →
      d x = e x

theorem TestAt.mono {x : G} {n m : ℕ} (h : TestAt t J Y x n) (h' : n ≤ m) :
    TestAt t J Y x m := by
  intro d e hd he hh
  exact h d e hd he fun i hi hi' => hh i (by omega) (by omega)

theorem OrbitGen.test (h : OrbitGen t J Y) (x : G) (hx : x ∈ J) :
    ∃ n, TestAt t J Y x n := by
  let L : Subgroup G :=
    { carrier := {x | x ∈ J ∧ ∃ n, TestAt t J Y x n}
      one_mem' := ⟨J.one_mem,0,fun _ _ hd he _ => hd.one.trans he.one.symm⟩
      inv_mem' := by
        rintro a ⟨ha,n,hn⟩
        refine ⟨J.inv_mem ha,n,?_⟩
        intro d e hd he heq
        rw [hd.inv ha,he.inv ha,hn d e hd he heq]
      mul_mem' := by
        rintro a b ⟨ha,n,hn⟩ ⟨hb,m,hm⟩
        refine ⟨J.mul_mem ha hb,max n m,?_⟩
        intro d e hd he heq
        rw [hd _ ha _ hb,he _ ha _ hb,hn.mono (le_max_left n m) d e hd he heq,
          hm.mono (le_max_right n m) d e hd he heq] }
  have hl : J ≤ L := by
    apply h.generate
    intro i y hy
    refine ⟨h.normal _ _ (h.subset hy),i.natAbs,fun _ _ _ _ he => ?_⟩
    exact he i (by omega) (by omega) y hy
  exact (hl hx).2

theorem OrbitGen.window (h : OrbitGen t J Y) {X : Set G} (hf : X.Finite) (hs : X ⊆ J) :
    ∃ n, ∀ x ∈ X, TestAt t J Y x n := by
  let _ := hf.to_subtype
  choose v hv using fun x : X => h.test x.val (hs x.property)
  obtain ⟨n,hn⟩ := (Set.finite_range v).bddAbove
  exact ⟨n,fun x hx => (hv ⟨x,hx⟩).mono (hn ⟨_,rfl⟩)⟩

theorem slide_test {x : G} {n : ℕ} (h : OrbitGen t J Y) (ht : TestAt t J Y x n)
    (j : ℕ) {d e : G → Cp 2} (hd : Law J d) (he : Law J e)
    (hh : ∀ i : ℤ, (j:ℤ)-n ≤ i → i ≤ (j:ℤ)+n → ∀ y ∈ Y, d (cy t i y) = e (cy t i y)) :
    d (cy t j x) = e (cy t j x) := by
  have shift {f : G → Cp 2} (hf : Law J f) : Law J (f ∘ cy t j) := by
    intro a ha b hb
    simp only [Function.comp_apply,map_mul,hf _ (h.normal _ _ ha) _ (h.normal _ _ hb)]
  apply ht _ _ (shift hd) (shift he)
  intro i hi hi' y hy
  simp only [Function.comp_apply,← cy_add]
  exact hh _ (by omega) (by omega) y hy

end Parafree.Coherence.Twin

end

/-!
## Products of shifted characters distinguish arbitrary finite messages
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u v

variable {G : Type u} [Group G] {t : G} {J W : Subgroup G} {Y : Set G}
    {I : Type v} {m n : ℕ}

def productCode (t : G) (d : I → G → Cp 2) (f : Fin m → I) (x : G) :=
  ∏ i : Fin m, d (f i) (cy t (-(i.val : ℤ)) x)

theorem product_law (h : OrbitGen t J Y) {d : I → G → Cp 2}
    (hd : ∀ i, Law J (d i)) (f : Fin m → I) : Law J (productCode t d f) := by
  intro x hx y hy
  simp only [productCode,map_mul,hd _ _ (h.normal _ _ hx) _ (h.normal _ _ hy),
    Finset.prod_mul_distrib]

theorem diagonal_term {d : G → Cp 2} (x : G) (i : Fin m) :
    d (cy t (-(i.val : ℤ)) (cy t i.val x)) = d x := by
  rw [← cy_add,neg_add_cancel,cy_zero]

theorem strict_term {d : G → Cp 2}
    (hv : ∀ x ∈ W, ∀ n : ℕ, 0 < n → d ((t^n)⁻¹*x*t^n) = 1)
    {x : G} (hx : x ∈ W) {i j : Fin m} (h : i < j) :
    d (cy t (-(j.val : ℤ)) (cy t i.val x)) = 1 := by
  rw [← cy_add,show -(j.val : ℤ)+i.val = -((j.val-i.val : ℕ) : ℤ) by omega,cy_neg]
  exact hv _ hx _ (by omega)

theorem recover_word {d : I → G → Cp 2} (X : I → I → G)
    (hx : ∀ i j, X i j ∈ W) (hne : ∀ i j, i ≠ j → d i (X i j) ≠ d j (X i j))
    (hv : ∀ i, ∀ x ∈ W, ∀ n : ℕ, 0 < n → d i ((t^n)⁻¹*x*t^n) = 1)
    {f g : Fin m → I}
    (h : ∀ i : Fin m, ∀ a b, productCode t d f (cy t i.val (X a b)) =
      productCode t d g (cy t i.val (X a b))) : f = g := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_contra hn
    let x := X (f i) (g i)
    let w := cy t i.val x
    have hh := h i (f i) (g i)
    have he : (∏ j ∈ Finset.univ.erase i, d (f j) (cy t (-(j.val : ℤ)) w)) =
        ∏ j ∈ Finset.univ.erase i, d (g j) (cy t (-(j.val : ℤ)) w) := by
      apply Finset.prod_congr rfl
      intro j hj
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with hj'|hj'
      · rw [ih j hj']
      exact (strict_term (hv _) (hx _ _) hj').trans (strict_term (hv _) (hx _ _) hj').symm
    change productCode t d f w = productCode t d g w at hh
    unfold productCode at hh
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul _ (fun j => d (g j) (cy t (-(j.val : ℤ)) w)) (Finset.mem_univ i),
      he] at hh
    have h' := mul_left_cancel hh
    simp only [w,diagonal_term] at h'
    exact hne _ _ hn h'

theorem separating_tests {c : I → W →* Cp 2} (hi : Function.Injective c) :
    ∃ X : I → I → G, (∀ a b, X a b ∈ W) ∧
      ∀ a b, a ≠ b → ∀ hx : X a b ∈ W, c a ⟨_,hx⟩ ≠ c b ⟨_,hx⟩ := by
  have he (a b : I) : ∃ x : W, a ≠ b → c a x ≠ c b x := by
    by_cases hn : a = b
    · exact ⟨1,fun h => (h hn).elim⟩
    by_contra! h
    exact hn (hi (MonoidHom.ext fun x => (h x).2))
  choose X hX using he
  exact ⟨fun a b => (X a b).val,fun a b => (X a b).property,fun a b h _ => hX a b h⟩

end Parafree.Coherence.Twin

end

/-!
## A uniform finite bound on the number of characters of an intersection
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u v

variable {G : Type u} [Group G] {t : G} {J W : Subgroup G} {Y : Set G}
    {I : Type v}

theorem codes_injection [Nonempty I] [Finite I]
    (h : OrbitGen t J Y) (hw : W ≤ J) (ht : Triangular t J W)
    {c : I → W →* Cp 2} (hi : Function.Injective c) :
    ∃ n : ℕ, 0 < n ∧ ∃ q : (Fin n → I) → Fin (n*2) → Y → Cp 2, Function.Injective q := by
  obtain ⟨X,hx,hx'⟩ := separating_tests hi
  have he : Set.range (Function.uncurry X) ⊆ J := by
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact hw (hx a b)
  obtain ⟨r,hr⟩ := h.window (Set.finite_range _) he
  let n := 2*r+1
  choose d hd hd' hv using fun i => ht (c i)
  have hn (a b : I) (hab : a ≠ b) : d a (X a b) ≠ d b (X a b) := by
    rw [hd' a ⟨_,hx a b⟩,hd' b ⟨_,hx a b⟩]
    exact hx' a b hab (hx a b)
  let q (f : Fin n → I) (i : Fin (n*2)) (y : Y) :=
    productCode t d f (cy t ((i.val : ℤ)-r) y.val)
  refine ⟨n,by omega,q,?_⟩
  intro f g hq
  apply recover_word X hx hn hv
  intro i a b
  have htest := hr (X a b) ⟨(a,b),rfl⟩
  apply slide_test h htest _ (product_law h hd f) (product_law h hd g)
  intro j hj hj' y hy
  let k : Fin (n*2) := ⟨(j+r).toNat,by omega⟩
  have hke : (k.val : ℤ)-r = j := by dsimp only [k];omega
  have hh := congrFun (congrFun hq k) ⟨y,hy⟩
  simp only [q,hke] at hh
  exact hh

theorem finite_edge_characters (h : OrbitGen t J Y) (hw : W ≤ J) (ht : Triangular t J W) :
    Finite (W →* Cp 2) := by
  let _ := h.finite.to_subtype
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite (Cp 2)
  let a := Fintype.card (Y → Cp 2)
  let m := a^2+1
  let _ : NeZero m := ⟨by omega⟩
  by_contra hn
  let _ : Infinite (W →* Cp 2) := ⟨hn⟩
  let c : Fin m → W →* Cp 2 := fun i => Infinite.natEmbedding _ i.val
  have hc : Function.Injective c := (Infinite.natEmbedding _).injective.comp Fin.val_injective
  obtain ⟨n,hn',q,hq⟩ := codes_injection h hw ht hc
  have hh := Fintype.card_le_of_injective q hq
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fun,Fintype.card_fin] at hh
  change m^n ≤ a^(n*2) at hh
  rw [Nat.mul_comm n,pow_mul] at hh
  exact (not_lt_of_ge hh) (Nat.pow_lt_pow_left (by omega : a^2 < m) hn'.ne')

theorem free_fg_of_finite_characters (L : Type u) [Group L] [IsFreeGroup L]
    [Finite (L →* Cp 2)] : Group.FG L := by
  let v (i j : IsFreeGroup.Generators L) : Cp 2 :=
    Multiplicative.ofAdd (if i = j then 1 else 0)
  let f (i : IsFreeGroup.Generators L) : L →* Cp 2 := IsFreeGroup.lift (v i)
  have hi : Function.Injective f := by
    intro i j h
    by_contra hn
    have he := DFunLike.congr_fun h (IsFreeGroup.of i)
    change IsFreeGroup.lift (v i) _ = IsFreeGroup.lift (v j) _ at he
    rw [IsFreeGroup.lift_of, IsFreeGroup.lift_of] at he
    have hh := congrArg Multiplicative.toAdd he
    simp [v, Ne.symm hn] at hh
  let _ := Finite.of_injective f hi
  let e := (IsFreeGroup.toFreeGroup L).symm
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

end Parafree.Coherence.Twin

end

/-!
## The orbit generators of a kernel in a prescribed finite cover
-/

noncomputable section

namespace Parafree.Coherence.Twin

open scoped Classical

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q]
    {χ : G →* Multiplicative ℤ} {t : G} {H : Subgroup G}

/-- Inputs are subgroups of a fixed ambient group. -/
theorem ambient_seed (h : H.FG) (ht : t ∈ H) (hv : (χ t).toAdd = 1) :
    ∃ Y : Set G, OrbitGen t (H ⊓ χ.ker) Y := by
  let ψ := χ.comp H.subtype
  let s : Splitting ψ := ⟨⟨t,ht⟩,hv⟩
  let _ := (Group.fg_iff_subgroup_fg _).mpr h
  obtain ⟨D,⟨S,hS⟩,hs⟩ := seed_fg s
  let i := H.subtype.comp ψ.ker.subtype
  have he (n : ℤ) (x : ψ.ker) : i ((action s ^ n) x) = cy t n (i x) := by
    rw [action_zpow]
    rfl
  refine ⟨i '' (S : Set ψ.ker),?_,S.finite_toSet.image _,?_,?_⟩
  · intro j x hx
    refine ⟨H.mul_mem (H.mul_mem (H.zpow_mem ht j) hx.1) (H.inv_mem (H.zpow_mem ht j)),?_⟩
    exact (inferInstance : χ.ker.Normal).conj_mem _ hx.2 _
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨x.val.property,x.property⟩
  intro L hL x hx
  have hl : L.comap i = ⊤ := by
    apply hs
    intro b hb j
    have hh : D ≤ (L.comap i).comap (action s ^ j).toMonoidHom := by
      rw [← hS,Subgroup.closure_le]
      intro y hy
      change i ((action s ^ j) y) ∈ L
      rw [he]
      exact hL _ _ ⟨y,hy,rfl⟩
    exact hh hb
  let y : ψ.ker := ⟨⟨x,hx.1⟩,hx.2⟩
  exact show y ∈ L.comap i from hl.symm ▸ Subgroup.mem_top y

def onHeight (χ : G →* Multiplicative ℤ) (t : G) : G →* G where
  toFun x := t ^ (χ x).toAdd
  map_one' := by rw [map_one,toAdd_one,zpow_zero]
  map_mul' := fun _ _ => by rw [map_mul,toAdd_mul,zpow_add]

theorem finite_seed (h : H.FG) (ht : t ∈ H) (hv : (χ t).toAdd = 1)
    [Finite Q] (π : G →* Q) :
    ∃ Y : Set G, OrbitGen t ((H ⊓ χ.ker) ⊓ π.ker) Y := by
  let u := π.comp (onHeight χ t)
  let L := π.eqLocus u
  have hl : π.ker ⊓ u.ker ≤ L := fun _ hx =>
    (MonoidHom.mem_ker.mp hx.1).trans (MonoidHom.mem_ker.mp hx.2).symm
  let _ : L.FiniteIndex := Subgroup.finiteIndex_of_le hl
  have ht' : t ∈ L := by
    change π t = π (t^(χ t).toAdd)
    rw [hv,zpow_one]
  let _ := (Group.fg_iff_subgroup_fg _).mpr h
  have hf : (H ⊓ L).FG := by
    let a : L.subgroupOf H ≃* ↥(H ⊓ L) :=
      { toFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
        invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    exact (Group.fg_iff_subgroup_fg _).mp
      (Group.fg_of_surjective (f := a.toMonoidHom) a.surjective)
  have he : (H ⊓ χ.ker) ⊓ π.ker = (H ⊓ L) ⊓ χ.ker := by
    ext x
    have hh (hx : x ∈ χ.ker) : x ∈ L ↔ x ∈ π.ker := by
      change π x = π (t ^ (χ x).toAdd) ↔ _
      rw [MonoidHom.mem_ker.mp hx,toAdd_one,zpow_zero,map_one,MonoidHom.mem_ker]
    exact ⟨fun h => ⟨⟨h.1.1,(hh h.1.2).mpr h.2⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1,h.2⟩,(hh h.2).mp h.1.2⟩⟩
  rw [he]
  exact ambient_seed hf ⟨ht,ht'⟩ hv

end Parafree.Coherence.Twin

end

/-!
## Finiteness of the edge intersection in a symmetric splitting
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Dehn.Extension Factor
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

theorem fg_of_finite_image {W : Subgroup G} {Q : Type u} [Group Q] [Finite Q]
    (π : G →* Q) (h : (W ⊓ π.ker).FG) : W.FG := by
  let V := W.map π
  have hex (y : V) : ∃ x ∈ W, π x = y.val := Subgroup.mem_map.mp y.property
  choose r hr hr' using hex
  obtain ⟨S,hS⟩ := h
  let X := (S : Set G) ∪ Set.range r
  refine (Subgroup.fg_iff W).mpr ⟨X,le_antisymm ?_ ?_,S.finite_toSet.union (Set.finite_range r)⟩
  · apply (Subgroup.closure_le _).mpr
    rintro x (hx|⟨y,rfl⟩)
    · have h' : x ∈ W ⊓ π.ker := hS ▸ Subgroup.subset_closure hx
      exact h'.1
    exact hr y
  intro x hx
  let y : V := ⟨π x,Subgroup.mem_map.mpr ⟨_,hx,rfl⟩⟩
  have h₁ : x*(r y)⁻¹ ∈ W ⊓ π.ker := by
    refine ⟨W.mul_mem hx (W.inv_mem (hr y)),MonoidHom.mem_ker.mpr ?_⟩
    rw [map_mul,map_inv,hr']
    exact mul_inv_cancel _
  have h₂ : W ⊓ π.ker ≤ Subgroup.closure X := hS ▸ Subgroup.closure_mono Set.subset_union_left
  have hh := (Subgroup.closure X).mul_mem (h₂ h₁)
    (show r y ∈ Subgroup.closure X from Subgroup.subset_closure (Or.inr ⟨y,rfl⟩))
  rwa [inv_mul_cancel_right] at hh

theorem right_le (χ : T.Character) : T.rightGroup ≤ χ.val.ker := by
  intro g hg
  obtain ⟨x,_,rfl⟩ := Subgroup.mem_map.mp hg
  exact MonoidHom.mem_ker.mpr (χ.base x)

theorem right_free {W : Subgroup G} (h : W ≤ T.rightGroup) : IsFreeGroup W := by
  let k := MonoidHom.ofInjective T.P.inj
  let _ : IsFreeGroup T.P.i.range := IsFreeGroup.ofMulEquiv k
  have hv : W ≤ T.P.i.range := by
    intro x hx
    obtain ⟨z,_,he⟩ := Subgroup.mem_map.mp (h hx)
    exact ⟨z,he⟩
  exact IsFreeGroup.ofMulEquiv (Subgroup.subgroupOfEquivOfLe hv)

/-- This uses no finiteness hypothesis on the kernel of the height character. -/
theorem edge_fg {H : Subgroup G} (h : H.FG) (ht : T.P.t ∈ H) :
    (T.rightGroup ⊓ H).FG := by
  obtain ⟨χ⟩ := T.character_exists
  obtain ⟨F,hF⟩ := T.triangular χ
  let J := (H ⊓ χ.val.ker) ⊓ F.π.ker
  have hw : T.rightGroup ⊓ J = (T.rightGroup ⊓ H) ⊓ F.π.ker := by
    ext x
    exact ⟨fun h => ⟨⟨h.1,h.2.1.1⟩,h.2.2⟩,
      fun h => ⟨h.1.1,⟨h.1.2,T.right_le χ h.1.1⟩,h.2⟩⟩
  obtain ⟨Y,hY⟩ := finite_seed h ht χ.stable F.π
  have he := hF J inf_le_right (inf_le_left.trans inf_le_right)
  have hc := finite_edge_characters hY inf_le_right he
  let _ : IsFreeGroup ↥(T.rightGroup ⊓ J) := T.right_free inf_le_left
  apply fg_of_finite_image F.π
  rw [← hw]
  exact (Group.fg_iff_subgroup_fg _).mp (free_fg_of_finite_characters _)

end Parafree.Coherence.Twin

end
