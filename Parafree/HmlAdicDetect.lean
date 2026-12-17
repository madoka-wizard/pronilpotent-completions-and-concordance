module

public import Parafree.HmlAdicTower
public import Parafree.FiniteDetection
public import Parafree.RegularPair
public import Parafree.LimitCross
public import Parafree.SeriesSystem
public import Parafree.FiniteCross
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Separation by continuous tests in quotients and their group algebras (generalizing ProImage)
-/

noncomputable section

namespace Parafree.Adic

universe u v w z

variable {F G J : Type u} [Group F] [Tests F] [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

open Fractions

def TestResidual (p : ℕ) (e : G →* F) (q : G →* J) : Prop :=
  ∀ x : J, x ≠ 1 → ∃ (R : Type u) (_ : Group R) (_ : Finite R), IsPGroup p R ∧
    ∃ f : J →* R, Small p e (f.comp q) ∧ f x ≠ 1

variable {e : G →* F} {q : G →* J}

theorem ClosedAt.testResidual (h : ClosedAt p e q.ker) (hq : Function.Surjective q) :
    TestResidual p e q := by
  intro x hx
  obtain ⟨g,rfl⟩ := hq x
  obtain ⟨H,ho,hk,hn⟩ := h g hx
  obtain ⟨U,hu,hN,hu'⟩ := ho.normal_refine
  let L := q.ker ⊔ U
  have hl : OpenAt p e L := hu.mono le_sup_right
  let _ := hl.finiteIndex
  have hm : q.ker ≤ (QuotientGroup.mk' L).ker := by
    rw [QuotientGroup.ker_mk']
    exact le_sup_left
  obtain ⟨f,_,he⟩ := Pro.through q (QuotientGroup.mk' L) (MonoidHom.id J) hm hq
  refine ⟨_,inferInstance,inferInstance,hl.quotient,f,?_,?_⟩
  · apply hl.mono
    intro y hy
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,he (q y) y rfl]
    exact (QuotientGroup.eq_one_iff _).mpr hy
  rw [he (q g) g rfl]
  exact fun h => hn (sup_le hk hu' ((QuotientGroup.eq_one_iff _).mp h))

theorem TestResidual.sub (h : TestResidual p e q) (H : Subgroup G) (U : Subgroup J)
    (t : H →* U) (ht : ∀ x, (t x).val = q x.val) : TestResidual p (e.comp H.subtype) t := by
  intro x hx
  obtain ⟨R,hr,hf,hR,f,hs,hn⟩ := h x.val (fun he => hx (Subtype.ext he))
  refine ⟨R,hr,hf,hR,f.comp U.subtype,?_,hn⟩
  exact (hs.pre H.subtype).of_ker fun y hy => MonoidHom.mem_ker.mpr
    (by change f (t y).val = 1;rw [ht];exact hy)

theorem detect_set (hr : TestResidual p e q) (S : Finset J) :
    ∃ (R : Type u) (_ : Group R) (_ : Finite R), IsPGroup p R ∧
      ∃ f : J →* R, Small p e (f.comp q) ∧ Set.InjOn f (S : Set J) := by
  classical
  let I := {t : ↥S × ↥S // t.1.val ≠ t.2.val}
  have ex (i : I) := hr (i.val.1.val * i.val.2.val⁻¹) (mt mul_inv_eq_one.mp i.property)
  choose R rg rf hp f hs hf using ex
  have ht : IsPGroup p (∀ i, R i) := by
    intro x
    choose n hn using fun i => hp i (x i)
    refine ⟨Finset.univ.sup n,?_⟩
    funext i
    change x i ^ p ^ Finset.univ.sup n = 1
    have hu : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ _)
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hu
    rw [hm,pow_add,pow_mul,hn,one_pow]
  refine ⟨_,inferInstance,inferInstance,ht,MonoidHom.pi f,?_,?_⟩
  · apply (open_iInf (fun i => (hs i).openAt)).mono
    intro x hx
    exact funext fun i => Subgroup.mem_iInf.mp hx i
  intro x hx y hy he
  by_contra hn
  let i : I := ⟨(⟨x,hx⟩,⟨y,hy⟩),hn⟩
  have hh : f i x = f i y := congrFun he i
  exact hf i (by change f i (x*y⁻¹) = 1;rw [map_mul,map_inv,hh,mul_inv_cancel])

theorem detect_ring (hr : TestResidual p e q) {a : GroupRing J p} (ha : a ≠ 0) :
    ∃ (R : Type u) (_ : Group R) (_ : Finite R), IsPGroup p R ∧
      ∃ f : J →* R, Small p e (f.comp q) ∧ push p f a ≠ 0 := by
  obtain ⟨R,hg,hf,hp,k,hk,hq⟩ := detect_set hr a.coeff.support
  refine ⟨R,hg,hf,hp,k,hk,fun h => ha ?_⟩
  exact push_injOn hq (Finset.Subset.refl _) (by simp) (h.trans (map_zero _).symm)

end Parafree.Adic

end

/-!
## Separating pairs by simultaneous lifts of the two continuous characters (generalizing ProPair)
-/

noncomputable section

namespace Parafree.Adic

universe u v w z

variable {F G J : Type u} [Group F] [Tests F] [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

open Fractions

variable {e : G →* F} {Q : Type u} [Group Q]

def DistinguishesAt (p : ℕ) (e : G →* F) (x y : G) : Prop :=
  ∃ χ : G →* Cp p, Small p e χ ∧ χ x = 1 ∧ χ y ≠ 1

theorem pair_at [FreeTests p F] (hi : Function.Injective e) (hp : p.Prime) {x y : G} (hn : ¬ Commute x y) :
    ∃ (B : Subgroup G) (hx : x ∈ B) (hy : y ∈ B), OpenAt p e B ∧
      DistinguishesAt p (e.comp B.subtype) (⟨x,hx⟩ : B) ⟨y,hy⟩ ∧
      DistinguishesAt p (e.comp B.subtype) (⟨y,hy⟩ : B) ⟨x,hx⟩ := by
  have hne : x*y*(y*x)⁻¹ ≠ 1 := fun e => hn (mul_inv_eq_one.mp e)
  obtain ⟨Q,hQ,hf,hq,f,hsf,he⟩ := small_residual hi hp hne
  rw [map_mul,map_inv,map_mul,map_mul,ne_eq,mul_inv_eq_one] at he
  let C := Subgroup.closure ({f x,f y} : Set Q)
  have hx : f x ∈ C := Subgroup.subset_closure (by simp)
  have hy : f y ∈ C := Subgroup.subset_closure (by simp)
  let a : C := ⟨_,hx⟩
  let b : C := ⟨_,hy⟩
  have hnc : ¬ Commute a b := fun e => he (congrArg Subtype.val e)
  have hs : Subgroup.closure ({a,b} : Set C) = ⊤ := closure_pair rfl _ _
  obtain ⟨χ,hχ,hχ'⟩ := finite_pair_char hp (hq.to_subgroup C) hnc hs
  obtain ⟨ψ,hψ,hψ'⟩ := finite_pair_char hp (hq.to_subgroup C)
    (x := b) (y := a) (fun e => hnc e.symm) (by rwa [Set.pair_comm])
  let B := C.comap f
  let q : B →* C := (f.comp B.subtype).codRestrict C (fun g => g.property)
  have ht : Small p (e.comp B.subtype) q := (hsf.pre B.subtype).restrict _
  exact ⟨B,hx,hy,hsf.openAt.mono (MonoidHom.ker_le_comap _ _),
    ⟨χ.comp q,ht.comp χ,hχ,hχ'⟩,⟨ψ.comp q,ht.comp ψ,hψ,hψ'⟩⟩

open MonoidAlgebra MulAction

theorem lift_cross_at [FreeTests p F] [Fintype Q] (hp : p.Prime) (hq : IsPGroup p Q)
    (q : G →* Q) (χ : G →* Cp p)
    (hs : Small p e q) (hχ : Small p e χ) :
    ∃ d : G → GroupRing Q p, Cross ((regular Q p).comp q) d ∧
      ∀ g, total Q p (d g) = (χ g).toAdd := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hc : IsPGroup p (Cp p) :=
    IsPGroup.of_card (n := 1) (by rw [pow_one]
                                  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p))
  have hd := Wreath.isPGroup hc hq
  obtain ⟨s,_,hl⟩ := (hχ.prod hs).lift hp hd (totalHom Q p) (total_onto Q p)
  have he (g : G) : (s g).right = q g :=
    congrArg Prod.snd (DFunLike.congr_fun hl g)
  refine ⟨fun x => baseVec Q p (s x),?_,fun g =>
    congrArg (fun z : Cp p × Q => z.1.toAdd) (DFunLike.congr_fun hl g)⟩
  intro x y
  dsimp only
  rw [map_mul,base_mul,he]
  rfl

theorem no_pair_at [FreeTests p F] [Fintype Q] (hp : p.Prime) (hq : IsPGroup p Q)
    {x y : G} (h₁ : DistinguishesAt p e x y) (h₂ : DistinguishesAt p e y x)
    (q : G →* Q) (hs : Small p e q) {a b : GroupRing Q p}
    (hr : ∀ d : G → GroupRing Q p, Cross ((regular Q p).comp q) d →
      a*d x + b*d y = 0) : a = 0 ∧ b = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Finite (GroupRing Q p) := finite_regular hp
  let A := relations p q x y
  by_contra hn
  have hn' : (⟨(a,b),hr⟩ : A) ≠ 0 := fun e => hn
    ⟨congrArg (fun v : A => v.val.1) e,congrArg (fun v : A => v.val.2) e⟩
  have ht : Nontrivial A := ⟨_,_,hn'⟩
  have hz : (0 : A) ∈ fixedPoints Q A := by
    intro t
    exact Subtype.ext (Prod.ext (mul_zero _) (mul_zero _))
  obtain ⟨v,hv,hne⟩ := hq.exists_fixed_point_of_prime_dvd_card_of_fixed_point A
    (p_dvd_card A hp) hz
  have hv₁ (t : Q) : regular Q p t * v.val.1 = v.val.1 :=
    congrArg (fun v : A => v.val.1) (hv t)
  have hv₂ (t : Q) : regular Q p t * v.val.2 = v.val.2 :=
    congrArg (fun v : A => v.val.2) (hv t)
  have hu (χ : G →* Cp p) (hc : Small p e χ) :
      (χ x).toAdd • v.val.1 + (χ y).toAdd • v.val.2 = 0 := by
    obtain ⟨d,hd,he⟩ := lift_cross_at hp hq q χ hs hc
    have hh := v.property d hd
    rwa [invariant_mul hv₁,invariant_mul hv₂,he,he] at hh
  obtain ⟨χ,hc,hχ,hχ'⟩ := h₁
  obtain ⟨ψ,hp',hψ,hψ'⟩ := h₂
  have hy : (χ y).toAdd ≠ 0 := fun e => hχ' (Multiplicative.toAdd.injective e)
  have hx : (ψ x).toAdd ≠ 0 := fun e => hψ' (Multiplicative.toAdd.injective e)
  have u := hu χ hc
  have w := hu ψ hp'
  rw [hχ,toAdd_one,zero_smul,zero_add] at u
  rw [hψ,toAdd_one,zero_smul,add_zero] at w
  exact hne (Subtype.ext (Prod.ext ((smul_eq_zero.mp w).resolve_left hx).symm
    ((smul_eq_zero.mp u).resolve_left hy).symm))

end Parafree.Adic

end

/-!
## The separating crossed homomorphism in a finitely generated subgroup (generalizing ProDetect)
-/

noncomputable section

namespace Parafree.Adic

universe u v w z

variable {F G J : Type u} [Group F] [Tests F] [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

open Fractions Submodule Finsupp

variable {e : G →* F} {Q : Type u} [Group Q]


theorem no_row_at [FreeTests p F] {x y : G} (hp : p.Prime)
    (h₁ : DistinguishesAt p e x y) (h₂ : DistinguishesAt p e y x)
    (q : G →* Q) (hr : TestResidual p e q) (a : GroupRing Q p) (ha : a ≠ 0) :
    a • single y 1 ∉ span (GroupRing Q p) (rows ((regular Q p).comp q) x) := by
  intro ht
  obtain ⟨b,hb⟩ := evaluate_row.{u,u,u} ht
  obtain ⟨P,hP,hf,hP',f,hf'',hf'⟩ := detect_ring hr ha
  let _ := Fintype.ofFinite P
  apply hf'
  refine (no_pair_at hp hP' h₁ h₂ (f.comp q) hf'' (a := push p f b) ?_).2
  intro d hd
  refine hb (push p f) d ?_
  intro g k
  change d (g*k) = _ + push p f (regular Q p (q g)) * _
  rw [push_reg]
  exact hd _ _


variable (M : Model Q p) (U : Subgroup Q)

theorem open_cross_at [FreeTests p F] (hp : p.Prime) (hi : Indicable Q) (hv : VirtAb Q)
    {x y : G}
    (h₁ : DistinguishesAt p e x y) (h₂ : DistinguishesAt p e y x) (q : G →* U) (hr : TestResidual p e q) :
    ∃ d : G → M.D, Cross (M.act.comp (U.subtype.comp q)) d ∧
      d x = 0 ∧ d y ≠ 0 ∧ ∀ g, d g ∈ hull M.act U := by
  let S := hull M.act U
  let f : GroupRing U p →+* S :=
    (M.on U).codRestrict S.toSubring (M.on_mem_hull U hp)
  have hf : Function.Injective f := fun _ _ he => M.on_inj U (congrArg Subtype.val he)
  have hL : ∀ a, Left f.range a := by
    intro a
    have ho := leftOre_range _ (M.on_inj U)
      (group_left_ore hp (hi.subgroup U) (hv.subgroup U))
    obtain ⟨_,⟨b,rfl⟩,hb,c,hc⟩ := ho.clear (M.hull_le U a.property)
    exact ⟨f b,⟨b,rfl⟩,fun h => hb (congrArg Subtype.val h),c,Subtype.ext hc⟩
  obtain ⟨d,hd,hx,hy⟩ := exists_cross_of_fraction hf hL (no_row_at hp h₁ h₂ q hr)
  refine ⟨fun g => (d g).val,?_,congrArg Subtype.val hx,fun e => hy (Subtype.ext e),
    fun g => (d g).property⟩
  intro g k
  have hh : (d (g*k)).val = (d g).val + M.on U (regular U p (q g)) * (d k).val :=
    congrArg Subtype.val (hd g k)
  rw [M.on_reg] at hh
  exact hh


theorem detects_image_at [FreeTests p F] (M : Model Q p) (hp : p.Prime)
    (hi : Indicable Q) (hv : VirtAb Q)
    {B : Subgroup G} [B.FiniteIndex]
    {x y : B} (h₁ : DistinguishesAt p (e.comp B.subtype) x y) (h₂ : DistinguishesAt p (e.comp B.subtype) y x)
    (q : G →* Q) (hs : Function.Surjective q) (hk : q.ker ≤ B) (hr : TestResidual p e q) :
    Detects (M.act.comp q) x.val y.val := by
  let U := B.map q
  let _ : U.FiniteIndex := Subgroup.finiteIndex_iff.mpr (ne_zero_of_dvd_ne_zero
    (Subgroup.finiteIndex_iff.mp (inferInstance : B.FiniteIndex)) (B.index_map_dvd hs))
  let t : B →* U := (q.comp B.subtype).codRestrict U
    (fun g => Subgroup.mem_map.mpr ⟨_,g.property,rfl⟩)
  obtain ⟨d,hd,hx,hy,hu⟩ := open_cross_at M U hp hi hv h₁ h₂ t
    (hr.sub B U t (fun _ => rfl))
  refine separate_induced B (M.act.comp q) d
    ((M.independent U hp hi hv).pullback q hk) hd ?_ hx hy
  have hh : hull M.act U ≤ hull (M.act.comp q) B := by
    refine Subfield.closure_mono ?_
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨z,hz,rfl⟩ := Subgroup.mem_map.mp hg
    exact ⟨_,hz,rfl⟩
  exact fun g => hh (hu g)


open Filter

theorem tower_detects [FreeTests p F] [Group.FG G] (he : Function.Injective e)
    (T : Tower G) (hp : p.Prime) (hc : ∀ i, ClosedAt p e (T.N i))
    (hf : ∀ H, OpenAt p e H → ∃ i, T.H i ≤ H)
    (L : T.stages hp) {x y : G} (hn : ¬ Commute x y) :
    Detects (T.limitModel hp L).act x y := by
  obtain ⟨B,hx,hy,hB,h₁,h₂⟩ := pair_at he hp hn
  obtain ⟨j,hj⟩ := hf _ hB
  let _ := hB.finiteIndex
  rw [T.limit_act]
  apply L.detects
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop j)] with i hi
  refine detects_image_at (T.model hp i) hp (T.indicable i) (T.virtAb i)
    h₁ h₂ _ (QuotientGroup.mk'_surjective _) ?_ ?_
  · rw [QuotientGroup.ker_mk']
    exact (T.le i).trans ((T.desc hi).trans hj)
  apply ClosedAt.testResidual _ (QuotientGroup.mk'_surjective _)
  rw [QuotientGroup.ker_mk']
  exact hc i

/-- The package used in §8 for a finitely generated abstract subgroup. -/
theorem finite_system [FreeTests p F] [Group.FG G] (he : Function.Injective e)
    (hp : p.Prime) : ∃ (T : Tower G) (M : Model G p), System T M ∧
      (∀ i, OpenAt p e (T.H i)) ∧ Nonempty (Family M.act) := by
  obtain ⟨T,ht,hc,hf⟩ := Tower_data he hp
  let L := T.canonical hp
  exact ⟨T,T.limitModel hp L,T.system hp L,ht,finite_family _
    (fun _ _ h => tower_detects he T hp hc hf L h)⟩

end Parafree.Adic

end
