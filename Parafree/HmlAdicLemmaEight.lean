module

public import Parafree.FixedComponents
public import Parafree.WeightAxis
public import Parafree.HmlAdicRigid
public import Parafree.RegularBundle
public import Parafree.HmlAdicCorrespondence
public import Parafree.FreeKernel
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The shifted high-degree term has empty truncation
-/

noncomputable section

namespace Parafree.Adic

open Fractions Fractions.Prepared MulAction

variable {G : Type} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} {A : Family M.act} {L : Window P m}

theorem high_power (a b : ℤ) (ha : a ≠ 0) : ∃ n : ℤ, b < n*a := by
  let k := max 1 (b+1)
  have hk : 1 ≤ k := le_max_left _ _
  have hb : b+1 ≤ k := le_max_right _ _
  by_cases h : 0 < a
  · have h₁ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) (show 0 ≤ k by omega)
    exact ⟨k,by rw [mul_one] at h₁; omega⟩
  have h₁ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ -a by omega) (show 0 ≤ k by omega)
  rw [mul_neg,mul_one] at h₁
  exact ⟨-k,by rw [neg_mul];omega⟩

theorem shift_zero (s : Bool) {x : M.D} (hx : L.Ready x) {v : G}
    (hv : v ∈ T.H m) (hw : L.W.val v ≠ 0) :
    ∃ n : ℤ, L.Cut s (M.act (v ^ n) * x) 0 := by
  have hn : (L.w s).val v ≠ 0 := by
    cases s <;> simp [Window.w,Weight.signed,hw]
  obtain ⟨t,ht,ht'⟩ := L.bottom s
  obtain ⟨d,hd⟩ := L.lower s hx (t := t) ⟨ht,ht'⟩
  obtain ⟨n,h⟩ := high_power _ (L.B-d) hn
  have hu := (T.H m).zpow_mem hv n
  refine ⟨n,.zero,fun g hg => ?_⟩
  rw [P.part_zero]
  split
  · rename_i hg'
    rw [P.part_left s g hu hx.1]
    have he : P.part s m ((v^n)⁻¹*g) x = 0 := by
      by_contra he
      have hh := hd _ ((T.H m).mul_mem ((T.H m).inv_mem hu) hg) he
      rw [(L.w s).mul _ ((T.H m).inv_mem hu) _ hg,(L.w s).inv hu,(L.w s).zpow hv] at hh
      omega
    rw [he,mul_zero]
  · rfl

theorem shift_fixed (R : Prepared L A) {u : L.W.char.ker} {v : G}
    (hv : v ∈ T.H m) (hw : L.W.val v ≠ 0) (hc : Commute u.val.val v) :
    ∃ y : R.cocycle.Vertex, u • y = y := by
  have hs (z : Index L A) : ∃ w : GroupRing (T.H m) p,
      regular (T.H m) p u.val * w + R.trunc u.val.val z = w := by
    obtain ⟨n,hn⟩ := shift_zero z.2.2 (R.ready z.1 u.val.val z.2.1) hv hw
    let a := v^n
    have hu : L.Cut z.2.2 (R.entry (a*u.val.val) z)
        (M.on (T.H m) (R.trunc a z)) := by
      rw [R.entry_mul]
      have h := (R.trunc_cut a z).add (R.entry_mem _ z)
        (mul_mem (System.act_all _ a) (R.entry_mem _ z)) hn
      rwa [add_zero] at h
    have he : R.trunc (u.val.val*a) z = R.trunc a z := by
      rw [(hc.zpow_right n).eq]
      exact M.on_inj _ ((R.trunc_cut _ z).unique hu)
    rw [R.trunc_mul] at he
    exact ⟨R.trunc a z,(add_comm _ _).trans he⟩
  choose w hw using hs
  exact ⟨⟨w⟩,Bundle.Vertex.ext (funext hw)⟩

end Parafree.Adic

end

/-!
## Escaping finitely many cosets in a noncyclic torsion-free abelian group
-/

noncomputable section

namespace Parafree.Adic

open Fractions MulAction

variable {K H G : Type} [Group K] [Group H] [Group G] {p : ℕ} {I : Type} {f : G →* H}

theorem power_inj (hf : NoFiniteSubgroups G) {n : ℕ} (hn : 0 < n)
    (hc : ∀ a b : G, Commute a b) : Function.Injective (fun a : G => a ^ n) := by
  intro a b he
  apply mul_inv_eq_one.mp
  have ht : IsOfFinOrder (a*b⁻¹) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by
      rw [(hc _ _).mul_pow,inv_pow,show a ^ n = b ^ n from he,mul_inv_cancel]⟩
  exact Subgroup.zpowers_eq_bot.mp (hf _ ht.finite_zpowers.to_subtype)

theorem noncyclic_finiteIndex (h : NoFiniteSubgroups G) (hc : ∀ a b : G, Commute a b)
    (hn : ¬ IsCyclic G) (U : Subgroup G) [U.FiniteIndex] : ¬ IsCyclic U := by
  intro hu
  let _ : U.Normal := ⟨fun n hn g => by rw [(hc g n).eq,mul_inv_cancel_right];exact hn⟩
  let i : G →* U := MonoidHom.mk' (fun g => ⟨g ^ U.index,U.pow_index_mem g⟩) (by
    intro x y
    exact Subtype.ext ((hc x y).mul_pow _))
  have hi : Function.Injective i := fun x y he => power_inj h
    (Nat.pos_of_ne_zero (Subgroup.finiteIndex_iff.mp inferInstance)) hc (congrArg Subtype.val he)
  exact hn (isCyclic_of_injective i hi)

theorem escape (hf : Function.Injective f) (h : NoFiniteSubgroups G)
    (hc : ∀ a b : G, Commute a b) (hn : ¬ IsCyclic G) (x : G)
    {S : Set H} (hs : S.Finite) :
    ∃ y : G, ∀ b ∈ S, ∀ a ∈ S, ∀ n : ℤ, f y * b ≠ f x ^ n * a := by
  let U := Subgroup.zpowers x
  let _ : U.Normal := ⟨fun n hn g => by rw [(hc g n).eq,mul_inv_cancel_right];exact hn⟩
  let π := QuotientGroup.mk' U
  have hu : Infinite (G ⧸ U) := by
    refine ⟨fun hu => ?_⟩
    let _ := Subgroup.finiteIndex_of_finite_quotient (H := U)
    exact noncyclic_finiteIndex h hc hn U (by unfold U;infer_instance)
  have he := ((hs.image2 (fun a b => a*b⁻¹) hs).preimage hf.injOn).image π
  obtain ⟨v,hv⟩ := he.exists_notMem
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective U v
  refine ⟨y,fun b hb a ha n hh => hv ⟨(x^n)⁻¹*y,?_,?_⟩⟩
  · apply Set.mem_image2.mpr
    refine ⟨a,ha,b,hb,?_⟩
    rw [map_mul,map_inv,map_zpow]
    symm
    apply eq_mul_inv_iff_mul_eq.mpr
    rw [mul_assoc,hh,inv_mul_cancel_left]
  · have hx : π (x ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.mem_zpowers_iff.mpr ⟨_,rfl⟩)
    rw [map_mul,map_inv,hx,inv_one,one_mul]

end Parafree.Adic

end

/-!
## Fixed vertices from finite support on the orbits of one element
-/

noncomputable section

namespace Parafree.Adic

open Fractions MulAction

variable {K H G : Type} [Group K] [Group H] [Group G] {p : ℕ} {I : Type} {f : G →* H}

theorem left_entry (x : H) (u : GroupRing H p) (b : H) :
    (regular H p x * u).coeff b = u.coeff (x⁻¹*b) := by
  rw [regular,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_single_mul_apply,one_mul]

theorem abelian_fixed (hf : Function.Injective f) (h : NoFiniteSubgroups G)
    (hc : ∀ a b : G, Commute a b) (hn : ¬ IsCyclic G)
    (c : G → GroupRing H p) (cross : ∀ a b, c (a*b) = c a + regular H p (f a)*c b) (x : G) :
    ∃ w : GroupRing H p, regular H p (f x)*w + c x = w := by
  classical
  let S := Function.support (c x).coeff
  obtain ⟨y,hy⟩ := escape hf h hc hn x (c x).coeff.hasFiniteSupport
  let D (b : H) := ∃ a ∈ S, ∃ n : ℤ, f x ^ n * a = b
  have covers (b : H) (hb : ¬ D b) : (c x).coeff b = 0 := by
    by_contra ht
    exact hb ⟨b,ht,0,by simp⟩
  have stable (b : H) : D ((f x)⁻¹*b) ↔ D b := by
    constructor
    · rintro ⟨a,ha,n,he⟩
      exact ⟨a,ha,1+n,by rw [zpow_add,zpow_one,mul_assoc,he,mul_inv_cancel_left]⟩
    · rintro ⟨a,ha,n,he⟩
      exact ⟨a,ha,-1+n,by rw [zpow_add,zpow_neg_one,mul_assoc,he]⟩
  have disjoint (b : H) (hb : D b) : (c x).coeff ((f y)⁻¹*b) = 0 := by
    by_contra ht
    obtain ⟨a,ha,n,rfl⟩ := hb
    exact hy _ ht a ha n (mul_inv_cancel_left _ _)
  let w : GroupRing H p := MonoidAlgebra.ofCoeff (Finsupp.filter D (c y).coeff)
  have he (b : H) : w.coeff b = if D b then (c y).coeff b else 0 :=
    Finsupp.filter_apply _ _ _
  refine ⟨w,MonoidAlgebra.ext (Finsupp.ext fun b => ?_)⟩
  rw [MonoidAlgebra.coeff_add,Finsupp.add_apply,left_entry,he,he,stable]
  by_cases hb : D b
  · rw [if_pos hb,if_pos hb,add_comm]
    have hu := congrArg (fun z : GroupRing H p => z.coeff b)
      ((cross x y).symm.trans ((congrArg c (hc x y).eq).trans (cross y x)))
    simp only [MonoidAlgebra.coeff_add,Finsupp.add_apply,left_entry,disjoint b hb,add_zero] at hu
    exact hu
  · rw [if_neg hb,if_neg hb,covers b hb,add_zero]

theorem bundle_fixed (c : Bundle K H p I) (h : NoFiniteSubgroups K)
    (B : Subgroup K) (hc : ∀ a ∈ B, ∀ b ∈ B, Commute a b) (hn : ¬ IsCyclic B)
    (x : B) : ∃ w : c.Vertex, x.val • w = w := by
  have hB := h.of_injective _ B.subtype_injective
  have hs (i : I) := abelian_fixed (p := p) (f := c.act.comp B.subtype)
    (c.inj.comp B.subtype_injective) hB (fun a b => Subtype.ext (hc _ a.property _ b.property))
    hn (fun a => c.val a.val i) (fun a b => c.mul _ _ i) x
  choose w hw using hs
  exact ⟨⟨w⟩,Bundle.Vertex.ext (funext hw)⟩

end Parafree.Adic

end

/-!
## Nontriviality of the intersection with the kernel of the character
-/

noncomputable section

namespace Parafree.Adic

open Fractions Fractions.Prepared MulAction

variable {G : Type} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} {A : Family M.act} {L : Window P m}

theorem noncyclic_intersection (h : Rigid G) (U : Subgroup G) [U.FiniteIndex] (C : Large G) :
    ¬ IsCyclic (C.val.group.subgroupOf U) := by
  let B := C.val.group
  have hn := noncyclic_finiteIndex (h.tf.of_injective _ B.subtype_injective)
    (fun x y => Subtype.ext (C.val.maximal.1 _ x.property _ y.property))
    C.property (U.subgroupOf B)
  intro hc
  have he : (U.subgroupOf B).map B.subtype = (B.subgroupOf U).map U.subtype := by
    rw [Subgroup.subgroupOf_map_subtype,Subgroup.subgroupOf_map_subtype,inf_comm]
  apply hn
  rw [(U.subgroupOf B).equivMapOfInjective B.subtype B.subtype_injective |>.isCyclic,he]
  exact ((B.subgroupOf U).equivMapOfInjective _ U.subtype_injective).isCyclic.mp hc

abbrev inside {U : Subgroup G} (χ : U →* Multiplicative ℤ) (C : Large G) :=
  C.val.group.comap (kernelInclusion χ)

theorem inside_nonzero (h : Rigid G) {U : Subgroup G} [U.FiniteIndex]
    (χ : U →* Multiplicative ℤ) (C : Large G) : inside χ C ≠ ⊥ := by
  let B := C.val.group.subgroupOf U
  intro hz
  have hi : Function.Injective (χ.comp B.subtype) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    let a : χ.ker := ⟨x.val,hx⟩
    have ha : a ∈ inside χ C := x.property
    have hb : a = 1 := Subgroup.mem_bot.mp (hz ▸ ha)
    exact Subtype.ext (congrArg (fun t : χ.ker => t.val) hb)
  exact noncyclic_intersection h U C (isCyclic_of_injective _ hi)

theorem flat_noncyclic (h : Rigid G) {U : Subgroup G} [U.FiniteIndex]
    (χ : U →* Multiplicative ℤ) (C : Large G)
    (hc : ∀ a : U, a.val ∈ C.val.group → χ a = 1) : ¬ IsCyclic (inside χ C) := by
  intro hi
  let B := C.val.group.subgroupOf U
  let a := B.subtype.codRestrict χ.ker (fun x => hc _ x.property)
  let b := a.codRestrict (inside χ C) (fun x => x.property)
  exact noncyclic_intersection h U C (isCyclic_of_injective b fun x y he =>
    Subtype.ext (congrArg (fun t : inside χ C => t.val.val) he))

theorem inside_commute {U : Subgroup G} (χ : U →* Multiplicative ℤ) (C : Large G)
    {x y : χ.ker} (hx : x ∈ inside χ C) (hy : y ∈ inside χ C) : Commute x y :=
  Subtype.ext (Subtype.ext (C.val.maximal.1 _ hx _ hy))

theorem formula17 (R : Prepared L A) {u v : G} (hu : u ≠ 1) (hv : v ≠ 1)
    (hc : Commute u v) (z : Index L A) :
    (M.act u - 1)⁻¹ * R.entry u z = (M.act v - 1)⁻¹ * R.entry v z := by
  have hd : Cross M.act (fun g => R.entry g z) := fun g k => R.entry_mul g k z
  have he := sub_eq_zero.mp (hd.remove_commuting hc (difference_ne M P.prime hu))
  change R.entry v z = _ at he
  rw [he,inv_mul_cancel_left₀ (difference_ne M P.prime hv)]

end Parafree.Adic

end

/-!
## The nonzero intersection in Lemma 8.1 fixes a unique vertex
-/

noncomputable section

namespace Parafree.Adic

open Fractions Fractions.Prepared MulAction

variable {G : Type} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} {A : Family M.act} {L : Window P m}

variable (R : Prepared L A)

theorem one_vertex (h : Rigid G) (C : Large G) (u : inside L.W.char C) :
    ∃ y : R.cocycle.Vertex, u.val • y = y := by
  by_cases hs : ∀ v : T.H m, v.val ∈ C.val.group → L.W.char v = 1
  · have hn := flat_noncyclic h _ _ hs
    have ht := h.tf.of_injective _ (kernelInclusion_injective L.W.char)
    exact bundle_fixed R.cocycle ht _ (fun _ hx _ hy => inside_commute _ C hx hy) hn u
  push Not at hs
  obtain ⟨v,hv,hn⟩ := hs
  exact shift_fixed R v.property (fun e => hn ((L.ker_eq v).mpr e))
    (C.val.maximal.1 _ u.property _ hv)

theorem one_fixed (h : Rigid G) {u : L.W.char.ker} (hu : u ≠ 1)
    {x y : R.cocycle.Vertex} (hx : u • x = x) (hy : u • y = y) : x = y := by
  let _ : Fact p.Prime := ⟨P.prime⟩
  exact Almost.unique_fixed R.cocycle.world
    (h.tf.of_injective _ (kernelInclusion_injective _)) hu hx hy

theorem vertex_iff (h : Rigid G) (C : Large G) (y : R.cocycle.Vertex) :
    inside L.W.char C ≤ stabilizer L.W.char.ker y ↔
      stabilizer L.W.char.ker y = inside L.W.char C := by
  refine ⟨fun hle => le_antisymm ?_ hle,fun he => he.ge⟩
  obtain ⟨x,hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (inside_nonzero h L.W.char C)
  have hn : x.val ≠ 1 := fun e => hx (Subtype.ext e)
  have hx' : kernelInclusion L.W.char x.val ≠ 1 := fun e =>
    hn (kernelInclusion_injective _ (e.trans (map_one _).symm))
  intro g hg
  by_cases he : g = 1
  · rw [he];exact Subgroup.one_mem _
  have hc := R.fixed_commute hg (hle x.property) he hn
  change kernelInclusion L.W.char g ∈ C.val.group
  apply (h.eq_cent C.val.maximal hx' x.property).ge
  exact mem_cent.mpr (hc.map _)

theorem vertex (h : Rigid G) (C : Large G) :
    ∃! y : R.cocycle.Vertex, inside L.W.char C ≤ stabilizer L.W.char.ker y := by
  obtain ⟨x,hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (inside_nonzero h L.W.char C)
  have hn : x.val ≠ 1 := fun e => hx (Subtype.ext e)
  obtain ⟨y,hy⟩ := one_vertex R h C x
  refine ⟨y,fun g hg => ?_,fun z hz => one_fixed R h hn (hz x.property) hy⟩
  apply mem_stabilizer_iff.mpr
  apply one_fixed R h hn _ hy
  rw [← mul_smul,(inside_commute _ C x.property hg).eq,mul_smul,hy]

end Parafree.Adic

end

/-!
## Equivariance, injectivity and the cyclic stabilizers in Lemma 8.1
-/

noncomputable section

namespace Parafree.Adic

open Fractions Fractions.Prepared MulAction

variable {G : Type} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} {A : Family M.act} {L : Window P m}

theorem in_large (h : Rigid G) {K : Type} [Group K] {f : K →* G} (hf : Function.Injective f)
    (B : Subgroup K) (hn : ¬ IsCyclic B) (hc : ∀ a ∈ B, ∀ b ∈ B, Commute a b) :
    ∃ C : Large G, B ≤ C.val.group.comap f := by
  obtain ⟨x,hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (nonzero_of_noncyclic hn)
  have he : f x.val ≠ 1 := fun e => hx (Subtype.ext (hf (e.trans (map_one _).symm)))
  let C : Point G := ⟨cent (f x.val),h.maximal he,fun e =>
    he (Subgroup.mem_bot.mp (e ▸ mem_self _))⟩
  have ht : B ≤ C.group.comap f :=
    fun a ha => mem_cent.mpr ((hc a ha x.val x.property).map f)
  have hn' : ¬ IsCyclic C.group := by
    intro hi
    have hu := Subgroup.isCyclic_of_le (Subgroup.map_le_iff_le_comap.mpr ht)
    exact hn ((B.equivMapOfInjective f hf).isCyclic.mpr hu)
  exact ⟨⟨C,hn'⟩,ht⟩

theorem inside_move {U : Subgroup G} (χ : U →* Multiplicative ℤ) (C : Large G) (a : χ.ker) :
    inside χ (kernelInclusion χ a • C) = (inside χ C).map (MulAut.conj a).toMonoidHom :=
  pull_move a C.val

theorem inside_inj (h : Rigid G) {U : Subgroup G} [U.FiniteIndex] (χ : U →* Multiplicative ℤ) :
    Function.Injective (inside χ) := by
  intro C D he
  obtain ⟨x,hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (inside_nonzero h χ C)
  have hn : x.val ≠ 1 := fun e => hx (Subtype.ext e)
  exact Subtype.ext (h.pull_unique (kernelInclusion_injective χ) hn x.property
    (show x.val ∈ inside χ D from he ▸ x.property))

theorem lemma81 (h : Rigid G) (R : Prepared L A) :
    ∃ j : Large G → R.cocycle.Vertex, Function.Injective j ∧
      (∀ C, inside L.W.char C ≠ ⊥ ∧
        ∀ y, inside L.W.char C ≤ stabilizer L.W.char.ker y ↔ y = j C) ∧
      (∀ C, stabilizer L.W.char.ker (j C) = inside L.W.char C) ∧
      (∀ (a : L.W.char.ker) C, j (kernelInclusion L.W.char a • C) = a • j C) ∧
      ∀ y ∉ Set.range j, IsCyclic (stabilizer L.W.char.ker y) := by
  have hv (C : Large G) : ∃ v : R.cocycle.Vertex, inside L.W.char C ≤ stabilizer L.W.char.ker v ∧
      ∀ y, inside L.W.char C ≤ stabilizer L.W.char.ker y → y = v := vertex R h C
  choose j hj hu using hv
  have hs (C : Large G) := (vertex_iff R h C _).mp (hj C)
  refine ⟨j,?_,fun C => ⟨inside_nonzero h _ _,fun y =>
    ⟨hu C y,fun e => e.symm ▸ hj C⟩⟩,hs,?_,?_⟩
  · intro C D he
    apply inside_inj h L.W.char
    rw [← hs,← hs,he]
  · intro a C
    symm
    apply hu
    rw [inside_move,stabilizer_smul_eq_stabilizer_map_conj,hs]
  · intro y hy
    by_contra hn
    have hc (a : L.W.char.ker) (ha : a ∈ stabilizer L.W.char.ker y)
        (b : L.W.char.ker) (hb : b ∈ stabilizer L.W.char.ker y) : Commute a b := by
      by_cases he : a = 1
      · rw [he];exact Commute.one_left _
      by_cases hf : b = 1
      · rw [hf];exact Commute.one_right _
      exact R.fixed_commute ha hb he hf
    obtain ⟨C,hC⟩ := in_large h (kernelInclusion_injective L.W.char) _ hn hc
    obtain ⟨x,hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (nonzero_of_noncyclic hn)
    exact hy ⟨C,one_fixed R h (fun e => hx (Subtype.ext e)) (hj C (hC x.property)) x.property⟩

end Parafree.Adic

end
