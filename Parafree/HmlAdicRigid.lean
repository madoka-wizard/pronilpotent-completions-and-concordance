module

public import Parafree.HmlAdicDetect
public import Parafree.HmlPrimeCover
public import Parafree.WeightedRow
public import Parafree.ProJointModel
public import Parafree.Derivation
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Commutative transitivity and self-normalizing centralizers
-/

noncomputable section

namespace Parafree.Adic

open Fractions Pro.Homology.Revised.Genus

variable {F G : Type} [Group F] [Tests F] [Group G] {p : ℕ} {e : G →* F}

/-- The properties of centralizers which are needed for the relative module. -/
structure Rigid (G : Type) [Group G] : Prop where
  tf : NoFiniteSubgroups G
  trans : ∀ {z x y : G}, z ≠ 1 → Commute z x → Commute z y → Commute x y
  conj : ∀ {x g : G}, x ≠ 1 → Commute x (g*x*g⁻¹) → Commute x g

theorem difference_ne (M : Model G p) (hp : p.Prime) {x : G} (hx : x ≠ 1) :
    M.act x - 1 ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro he
  have hh : regular G p x = regular G p 1 := M.faithful
    ((sub_eq_zero.mp he).trans (by rw [map_one,map_one]))
  exact hx (MonoidAlgebra.of_injective hh)

theorem finite_rigid [FreeTests p F] [Group.FG G] (he : Function.Injective e)
    (hp : p.Prime) : Rigid G := by
  obtain ⟨T,M,_,_,⟨A⟩⟩ := finite_system he hp
  constructor
  · intro H hH
    by_contra h
    obtain ⟨_,u,f,x,hx⟩ := coordinate T _ h
    let q := f.comp (Subgroup.inclusion u)
    exact power_nonzero q (x := x) hx (orderOf_pos x) (by rw [pow_orderOf_eq_one,map_one])
  · intro z x y hz hzx hzy
    by_cases hx : x = 1
    · rw [hx]
      exact Commute.one_left _
    apply A.detects
    intro i
    have hu := difference_ne M hp hz
    have h₁ := sub_eq_zero.mp ((A.cross i).remove_commuting hzx hu)
    have h₂ := sub_eq_zero.mp ((A.cross i).remove_commuting hzy hu)
    rw [h₁, mul_assoc (M.act y-1),inv_mul_cancel_left₀ (difference_ne M hp hx)]
    exact h₂
  · intro x g hx hc
    apply A.detects
    intro i
    let b := removeInner M.act (A.val i) x
    have ht : Cross M.act b := (A.cross i).remove x
    have hd := difference_ne M hp hx
    have hb : b x = 0 := (A.cross i).remove_commuting (Commute.refl x) hd
    have hu : b (g*x*g⁻¹) = 0 := (A.cross i).remove_commuting hc hd
    have he := congrArg b (show g*x*g⁻¹*g = g*x by group)
    rw [ht (g*x*g⁻¹) g,hu,ht g x,hb,mul_zero,add_zero,zero_add] at he
    have hg : g*x*g⁻¹ ≠ 1 := by
      intro h
      have heq : g*x = g := by simpa using mul_inv_eq_one.mp h
      exact hx (mul_left_cancel (heq.trans (mul_one _).symm))
    have hh : (M.act (g*x*g⁻¹) - 1) * b g = 0 := by rw [sub_mul,one_mul,he,sub_self]
    rw [mul_assoc]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (difference_ne M hp hg))

theorem rigid [FreeTests p F] (he : Function.Injective e) (hp : p.Prime) : Rigid G := by
  classical
  have hr (U : Subgroup G) [Group.FG U] : Rigid U :=
    finite_rigid (e := e.comp U.subtype) (he.comp U.subtype_injective) hp
  have h (x y z : G) : ∃ U : Subgroup G, Rigid U ∧ x ∈ U ∧ y ∈ U ∧ z ∈ U := by
    let s : Finset G := {x,y,z}
    let _ := Pro.localFG s
    exact ⟨Pro.localGroup s,hr _,Subgroup.subset_closure (by simp [s]),
      Subgroup.subset_closure (by simp [s]),Subgroup.subset_closure (by simp [s])⟩
  constructor
  · intro H hH
    have hh := (hr H).tf ⊤ (by infer_instance)
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    exact congrArg Subtype.val (show (⟨x,hx⟩ : H) = 1 from
      Subgroup.mem_bot.mp (hh ▸ Subgroup.mem_top _))
  · intro z x y hz hx hy
    obtain ⟨U,hu,h₁,h₂,h₃⟩ := h x y z
    exact congrArg Subtype.val (hu.trans (z := ⟨z,h₃⟩) (x := ⟨x,h₁⟩) (y := ⟨y,h₂⟩)
      (fun he => hz (congrArg Subtype.val he)) (Subtype.ext hx) (Subtype.ext hy)).eq
  · intro x g hx hc
    obtain ⟨U,hu,h₁,h₂,_⟩ := h x g g
    exact congrArg Subtype.val (hu.conj (x := ⟨x,h₁⟩) (g := ⟨g,h₂⟩)
      (fun he => hx (congrArg Subtype.val he)) (Subtype.ext hc)).eq

end Parafree.Adic

end

/-!
## A single generator in all finite images of a nonzero abelian subgroup
-/

noncomputable section

namespace Parafree.Adic

open Fractions Pro.Homology.Revised.Genus

variable {F G : Type} [Group F] [Tests F] [Group G] {p : ℕ} {e : G →* F}

theorem determinant [FreeTests p F] (hp : p.Prime) {a b : G →* Cp p}
    (ha : Small p e a) (hb : Small p e b) {x y : G} (hxy : Commute x y) :
    (a x).toAdd * (b y).toAdd = (a y).toAdd * (b x).toAdd := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ht : IsPGroup p (Heis p) := by
    exact (congrArg (fun m => IsPGroup p (Heis m)) (pow_one p)).mp (Heis.primeGroup p 1)
  obtain ⟨u,_,hu⟩ := (ha.prod hb).lift hp ht (Heis.projection p) (Heis.onto p)
  have he (v : G) : (u v).a = (a v).toAdd :=
    congrArg (fun z : Cp p × Cp p => z.1.toAdd) (DFunLike.congr_fun hu v)
  have hf (v : G) : (u v).b = (b v).toAdd :=
    congrArg (fun z : Cp p × Cp p => z.2.toAdd) (DFunLike.congr_fun hu v)
  simpa only [he,hf] using Heis.determinant (hxy.map u)

theorem character [FreeTests p F] [Nontrivial G] (he : Function.Injective e)
    (hp : p.Prime) : ∃ f : G →* Cp p, Small p e f ∧ Function.Surjective f := by
  obtain ⟨x,hx⟩ := exists_ne (1 : G)
  obtain ⟨R,hR,hf,hp',q,hq,h⟩ := small_residual he hp hx
  let _ : Nontrivial q.range := ⟨q.rangeRestrict x,1,fun k => h (congrArg Subtype.val k)⟩
  obtain ⟨a,ha⟩ := finite_p_group_character hp (hp'.to_subgroup q.range)
  have ht : Small p e q.rangeRestrict := hq.restrict _
  exact ⟨_,ht.comp a,ha.comp q.rangeRestrict_surjective⟩

theorem primitive [FreeTests p F] [Nontrivial G] (he : Function.Injective e)
    (hp : p.Prime) (hc : ∀ a b : G, Commute a b) :
    ∃ x : G, x ≠ 1 ∧ ∀ {R : Type} [Group R] [Finite R] (q : G →* R),
      IsPGroup p R → Small p e q → ∀ y : G, ∃ n : ℕ, q x ^ n = q y := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha,hs⟩ := character he hp
  obtain ⟨t,ht⟩ := exists_ne (1 : Cp p)
  obtain ⟨x,rfl⟩ := hs t
  refine ⟨x,fun h => ht (by rw [h,map_one]),?_⟩
  intro R hR hf q hq hq' y
  let g := q.rangeRestrict
  have hg : Small p e g := hq'.restrict _
  have hu : Subgroup.zpowers (g x) = ⊤ := by
    by_contra hn
    obtain ⟨M,hm,hM,hne⟩ := maximal_normal hp (hq.to_subgroup q.range) hn
    let _ : Nontrivial (q.range ⧸ M) := QuotientGroup.nontrivial_iff.mpr hne
    obtain ⟨f,hf⟩ := finite_p_group_character hp ((hq.to_subgroup q.range).to_quotient M)
    let b := f.comp ((QuotientGroup.mk' M).comp g)
    have hb : Small p e b := (hg.comp _).comp _
    have hx : b x = 1 := by
      change f (↑(g x) : q.range ⧸ M) = 1
      rw [(QuotientGroup.eq_one_iff _).mpr (hm (Subgroup.mem_zpowers _)),map_one]
    have hs' : Function.Surjective b :=
      hf.comp ((QuotientGroup.mk'_surjective M).comp q.rangeRestrict_surjective)
    obtain ⟨w,hw⟩ := hs' (a x)
    have hd := determinant hp ha hb (hc x w)
    rw [hx,hw,toAdd_one,mul_zero] at hd
    exact ht (Multiplicative.toAdd.injective (mul_self_eq_zero.mp hd))
  obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp
    ((isOfFinOrder_of_finite (g x)).mem_powers_iff_mem_zpowers.mpr
      (show g y ∈ Subgroup.zpowers (g x) from hu ▸ Subgroup.mem_top _))
  exact ⟨n,congrArg Subtype.val hn⟩

end Parafree.Adic

end

/-!
## Maximal abelian subgroups and their normalizers
-/

noncomputable section

namespace Parafree.Adic

open Fractions Pro.Homology.Revised.Genus

variable {F G : Type} [Group F] [Tests F] [Group G] {p : ℕ} {e : G →* F}

abbrev cent (x : G) := Subgroup.centralizer ({x} : Set G)

theorem mem_cent {x y : G} : y ∈ cent x ↔ Commute y x :=
  Subgroup.mem_centralizer_singleton_iff

theorem mem_self (x : G) : x ∈ cent x := mem_cent.mpr (Commute.refl x)

theorem Rigid.maximal (h : Rigid G) {x : G} (hx : x ≠ 1) :
    MaximalAbelian (cent x) := by
  constructor
  · intro a ha b hb
    exact h.trans hx (mem_cent.mp ha).symm (mem_cent.mp hb).symm
  · intro H hh hH y hy
    exact mem_cent.mpr (hH _ hy _ (hh (mem_self _)))

theorem Rigid.eq_cent (h : Rigid G) {A : Subgroup G} (ha : MaximalAbelian A)
    {x : G} (hx : x ≠ 1) (hx' : x ∈ A) : A = cent x := by
  have he : A ≤ cent x := fun a hm => mem_cent.mpr (ha.1 _ hm _ hx')
  exact le_antisymm he (ha.2 _ he (h.maximal hx).1)

theorem Rigid.unique (h : Rigid G) {A B : Subgroup G}
    (ha : MaximalAbelian A) (hb : MaximalAbelian B) {x : G} (hx : x ≠ 1)
    (hu : x ∈ A) (hv : x ∈ B) : A = B :=
  (h.eq_cent ha hx hu).trans (h.eq_cent hb hx hv).symm

theorem Rigid.malnormal (h : Rigid G) {A : Subgroup G} (ha : MaximalAbelian A)
    {x g : G} (hx : x ≠ 1) (hu : x ∈ A) (hv : g*x*g⁻¹ ∈ A) : g ∈ A := by
  rw [h.eq_cent ha hx hu]
  exact mem_cent.mpr (h.conj hx (ha.1 x hu _ hv)).symm

theorem Rigid.normalizer (h : Rigid G) {A : Subgroup G} (ha : MaximalAbelian A)
    (hn : A ≠ ⊥) : Subgroup.normalizer (A : Set G) = A := by
  obtain ⟨x,hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hn
  refine le_antisymm (fun g hg => ?_) Subgroup.le_normalizer
  exact h.malnormal ha (x := x.val) (fun he => hx (Subtype.ext he)) x.property
    ((Subgroup.mem_normalizer_iff.mp hg x.val).mp x.property)

theorem Rigid.not_finite (h : Rigid G) {x : G} (hx : x ≠ 1) : ¬ IsOfFinOrder x := by
  intro hf
  let _ : Finite (Subgroup.zpowers x) := hf.finite_zpowers.to_subtype
  exact hx (Subgroup.zpowers_eq_bot.mp (h.tf _ inferInstance))

end Parafree.Adic

end
