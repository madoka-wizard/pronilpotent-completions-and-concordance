module

public import Parafree.HmlPrimeCover
public import Parafree.HmlChange
public import Parafree.HmlCentralPiece
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Schreier
public import Parafree.MagnusResidual
public import Mathlib.Order.Zorn
public import Parafree.HmlUpper
public import Parafree.HmlTransfer
public import Parafree.HmlDiagram
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Vanishing in degree two using two distinct large primes
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Genus

open Coeff Finsupp groupHomology

variable {G H : Type} [Group G] [Group H] {p r : ℕ}

theorem up_chains (ι : Type) :
    Function.Bijective (chain (ι := ι) (1 : ULift.{0} ℤ)) := by
  let f := chain (ι := ι) (1 : ULift.{0} ℤ)
  let g : (ι →₀ ULift.{0} ℤ) →+ (ι →₀ ℤ) :=
    AddMonoidHom.mk' (fun x => x.mapRange ULift.down rfl)
      (by intro x y; ext i; rfl)
  have he (i : ι) (n : ℤ) : f (single i n) = single i (ULift.up n) := by
    unfold f
    rw [chain_single]
    congr 1
    apply ULift.ext
    change n • (1 : ℤ) = n
    rw [smul_eq_mul,mul_one]
  have hg (i : ι) (n : ULift.{0} ℤ) : g (single i n) = single i n.down :=
    mapRange_single (f := ULift.down) (hf := rfl)
  constructor
  · have hl (x : ι →₀ ℤ) : g (f x) = x := by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add,map_add,hx,hy]
      | single i n => rw [he,hg]
    exact Function.LeftInverse.injective (g := g) hl
  intro x
  refine ⟨g x,?_⟩
  change f (g x) = x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single i n => rw [hg,he]

/-- Removing the universe lift requires no hypothesis on H₁. -/
theorem unlift (h : IntegralHomologyVanishes G) : Subsingleton (Surface.second ℤ G) := by
  let V := ULift.{0} ℤ
  let A := T ℤ G ℤ
  let B := T V G V
  have hs : Subsingleton (Surface.second V G) :=
    ModuleCat.subsingleton_of_isZero (h 2 le_rfl)
  have hz (x : Surface.second ℤ G) : x = 0 := by
    obtain ⟨z,rfl⟩ := pi₂_surj A x
    apply (pi₂_kernel z).mpr
    have hu := (pi₂_kernel (cycles V (1 : V) z)).mp (Subsingleton.elim _ _)
    obtain ⟨w,hw⟩ := hu
    obtain ⟨y,rfl⟩ := (up_chains _).2 w
    refine ⟨y,(up_chains _).1 ?_⟩
    rw [← chain_d₃ V (1 : V)]
    exact hw
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- It is enough that the target be residually p for arbitrarily large primes. -/
def ManyPrimes (H : Type) [Group H] : Prop :=
  ∀ m : ℕ, ∃ p : ℕ, m < p ∧ p.Prime ∧ ResiduallyP H p

theorem Same.data [Group.FG G] [Nontrivial H] [Subsingleton (Surface.second ℤ G)]
    (h : Same G H) (hH : ManyPrimes H) (m : ℕ) :
    ∃ p r : ℕ, m < p ∧ Data H p r := by
  obtain ⟨r,ι,hι,d,hd,⟨E⟩⟩ := ab_decomposition (G := G)
  let _ : ∀ i, NeZero (d i) := fun i => ⟨hd i⟩
  let V := (i : ι) → ZMod (d i)
  obtain ⟨p,hp,hpr,hres⟩ := hH (max m (Nat.card V))
  have hg : Good G p r := ⟨V,inferInstance,inferInstance,
    fun h => (Nat.not_le_of_lt (by omega : Nat.card V < p))
      (Nat.le_of_dvd Nat.card_pos h),⟨E⟩⟩
  have hl := h.lifts hpr hg
  exact ⟨p,r,by omega,hpr,hl,hres,rank_pos hl hres⟩

theorem Same.vanishes [Group.FG G] [Group.FG H] (h : Same G H) (hH : ManyPrimes H)
    (hg : Subsingleton (Surface.second ℤ G)) : IntegralHomologyVanishes H := by
  rcases subsingleton_or_nontrivial H with hs|hn
  · exact homology_subsingleton H
  obtain ⟨p,r,_,d⟩ := h.data hH 0
  obtain ⟨q,s,hq,e⟩ := h.data hH p
  exact two_primes d e hq.ne

theorem many_iff [Group.FG G] [Group.FG H] (h : Same G H)
    (hG : ManyPrimes G) (hH : ManyPrimes H) :
    Subsingleton (Surface.second ℤ G) ↔ Subsingleton (Surface.second ℤ H) :=
  ⟨fun hg => unlift (h.vanishes hH hg),fun hh => unlift (h.symm.vanishes hG hh)⟩

end Parafree.Pro.Homology.Revised.Genus

end

/-!
## Central powers in finitely generated nilpotent groups
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Nil

open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] {p : ℕ}

/-- No torsion at the primes other than p. -/
def Pure (G : Type) [Group G] (p : ℕ) : Prop :=
  ∀ (x : G) (m : ℕ), ¬ p ∣ m → x^m = 1 → x = 1

theorem comm_pow {x y : G} (h : Commute x ⁅x,y⁆) (n : ℕ) :
    ⁅x^n,y⁆ = ⁅x,y⁆^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,commutatorElement_one_left]
  | succ n ih =>
    rw [pow_succ,commutatorElement_mul_left_eq_conj_mul,
      (h.pow_left n).eq,mul_inv_cancel_right,ih,pow_succ']

/-- A root of central order prime to p is central. -/
theorem Pure.central [Group.IsNilpotent G] (h : Pure G p)
    {x : G} {m : ℕ} (hm : ¬ p ∣ m) (hc : x^m ∈ center G) : x ∈ center G := by
  have ha (n : ℕ) (y : G) (hy : y ∈ Subgroup.upperCentralSeries G n) : Commute x y := by
    induction n generalizing y with
    | zero =>
      rw [Subgroup.upperCentralSeries_zero,mem_bot] at hy
      rw [hy]
      exact Commute.one_right _
    | succ n ih =>
      have hz := Subgroup.mem_upperCentralSeries_succ_iff.mp hy x
      have hh : ⁅x,y⁆ ∈ Subgroup.upperCentralSeries G n := by
        rw [← commutatorElement_inv]
        exact (Subgroup.upperCentralSeries G n).inv_mem hz
      apply commutatorElement_eq_one_iff_commute.mp
      apply h _ _ hm
      rw [← comm_pow (ih _ hh),commutatorElement_eq_one_iff_mul_comm]
      exact (mem_center_iff.mp hc _).symm
  exact mem_center_iff.mpr fun y =>
    (ha (Group.nilpotencyClass G) y (by rw [Subgroup.upperCentralSeries_nilpotencyClass];trivial)).symm.eq

theorem quotient_center_torsion [Group.FG G]
    (h : ∀ z ∈ center G, IsOfFinOrder z) :
    ∀ z ∈ center (G ⧸ center G), IsOfFinOrder z := by
  classical
  intro z hz
  let q := QuotientGroup.mk' (center G)
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (center G) z
  have hc (y : G) : ⁅x,y⁆ ∈ center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅x,y⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.mp hz (q y)).symm
  obtain ⟨S,hS⟩ := Group.fg_def.mp (inferInstance : Group.FG G)
  let n := ∏ y ∈ S, orderOf ⁅x,y⁆
  have hn : 0 < n := Finset.prod_pos fun y _ => (h _ (hc y)).orderOf_pos
  have hl : closure (S : Set G) ≤ centralizer ({x^n} : Set G) := by
    apply (closure_le _).mpr
    intro y hy
    apply mem_centralizer_singleton_iff.mpr
    symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    have hu : Commute x ⁅x,y⁆ := mem_center_iff.mp (hc y) _
    rw [comm_pow hu]
    exact orderOf_dvd_iff_pow_eq_one.mp
      (Finset.dvd_prod_of_mem (fun y => orderOf ⁅x,y⁆) hy)
  rw [hS] at hl
  have hx : x^n ∈ center G := mem_center_iff.mpr fun y =>
    mem_centralizer_singleton_iff.mp (hl (mem_top y))
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by
    rw [← map_pow];exact (QuotientGroup.eq_one_iff _).mpr hx⟩

theorem finite_of_center_torsion (G : Type) [Group G] [Group.IsNilpotent G] :
    ∀ [Group.FG G], (∀ z ∈ center G, IsOfFinOrder z) → Finite G := by
  apply Group.nilpotent_center_quotient_ind
    (P := fun A _ _ => ∀ [Group.FG A], (∀ z ∈ center A, IsOfFinOrder z) → Finite A)
  · intro A _ _ _ _
    infer_instance
  intro A _ _ ih _ h
  let _ := ih (quotient_center_torsion h)
  let _ : (center A).FiniteIndex := finiteIndex_of_finite_quotient
  apply (finite_iff_finite_and_finiteIndex (center A)).mpr
  let _ : CommGroup (center A) :=
    { (inferInstance : Group (center A)) with
      mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.property x.val) }
  refine ⟨CommGroup.finite_of_fg_isMulTorsion _ ?_,inferInstance⟩
  intro a
  obtain ⟨n,hn,ha⟩ := (h a.val a.property).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext ha⟩

theorem Pure.finite [Finite G] (h : Pure G p) (hp : p.Prime) : IsPGroup p G := by
  intro x
  suffices ∀ (n : ℕ), 0 < n → ∀ y : G, y^n = 1 → ∃ k : ℕ, y^(p^k) = 1 from
    this _ (orderOf_pos x) _ (pow_orderOf_eq_one x)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn y hy
    by_cases hd : p ∣ n
    · obtain ⟨k,rfl⟩ := hd
      have hk : 0 < k := Nat.pos_of_mul_pos_left hn
      have hlt : k < p*k := lt_mul_of_one_lt_left hk hp.one_lt
      obtain ⟨j,hj⟩ := ih k hlt hk (y^p) (by rwa [← pow_mul])
      exact ⟨j+1,by rw [pow_succ',pow_mul,hj]⟩
    exact ⟨0,by rw [pow_zero,pow_one];exact h _ _ hd hy⟩

end Parafree.Pro.Homology.Revised.Nil

end

/-!
## Saturating a central subgroup away from a fixed prime
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Nil

open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] {p : ℕ}

def ClosedAtPrime (N : Subgroup G) (p : ℕ) : Prop :=
  ∀ (x : G) (m : ℕ), ¬ p ∣ m → x^m ∈ N → x ∈ N

theorem ClosedAtPrime.quotient {N : Subgroup G} [N.Normal]
    (h : ClosedAtPrime N p) : Pure (G ⧸ N) p := by
  intro x m hm hx
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N x
  rw [← map_pow] at hx
  exact (QuotientGroup.eq_one_iff _).mpr (h _ m hm ((QuotientGroup.eq_one_iff _).mp hx))

theorem ClosedAtPrime.comap {H : Type} [Group H] {N : Subgroup H}
    (h : ClosedAtPrime N p) (f : G →* H) : ClosedAtPrime (N.comap f) p := by
  intro x n hn hx
  exact h _ n hn (by rw [← map_pow];exact hx)

variable [Group.IsNilpotent G] (hp : p.Prime) (h : Pure G p)
  {A : Subgroup G} (hc : A ≤ center G)

def sat (h : Pure G p) (hp : p.Prime) (hc : A ≤ center G) : Subgroup G where
  carrier := {x | ∃ n : ℕ, ¬ p ∣ n ∧ x^n ∈ A}
  one_mem' := ⟨1,hp.not_dvd_one,by rw [one_pow];exact A.one_mem⟩
  mul_mem' := by
    rintro x y ⟨m,hm,hx⟩ ⟨n,hn,hy⟩
    have hxy : Commute x y := mem_center_iff.mp (h.central hn (hc hy)) _
    refine ⟨m*n,fun hd => (hp.dvd_mul.mp hd).elim hm hn,?_⟩
    rw [hxy.mul_pow,pow_mul (x) m n,Nat.mul_comm m n,pow_mul (y) n m]
    exact A.mul_mem (A.pow_mem hx n) (A.pow_mem hy m)
  inv_mem' := by
    rintro x ⟨m,hm,hx⟩
    exact ⟨m,hm,by rw [inv_pow];exact A.inv_mem hx⟩

theorem sat_center : sat h hp hc ≤ center G := by
  rintro x ⟨m,hm,hx⟩
  exact h.central hm (hc hx)

theorem sat_closed : ClosedAtPrime (sat h hp hc) p := by
  rintro x m hm ⟨n,hn,hx⟩
  exact ⟨m*n,fun hd => (hp.dvd_mul.mp hd).elim hm hn,by rwa [pow_mul]⟩

theorem sat_le : A ≤ sat h hp hc := fun _ hx =>
  ⟨1,hp.not_dvd_one,by rwa [pow_one]⟩

theorem isolate (x : G) (hx : x ≠ 1) {z : G} (hz : z ∈ center G) (hi : ¬ IsOfFinOrder z)
    (ht : Pure G p) (hp : p.Prime) :
    ∃ B : Subgroup G, B.Normal ∧ ClosedAtPrime B p ∧ B ≠ ⊥ ∧ x ∉ B := by
  let A (k : ℕ) := zpowers (z^(p^k))
  have ha (k : ℕ) : A k ≤ center G := zpowers_le.mpr ((center G).pow_mem hz _)
  let B (k : ℕ) := sat ht hp (ha k)
  have he : ∃ k, x ∉ B k := by
    by_contra! hmem
    obtain ⟨a,ha',ha''⟩ := (show ∃ a : ℕ, ¬ p ∣ a ∧ x^a ∈ A 0 from hmem 0)
    obtain ⟨b,hb⟩ := mem_zpowers_iff.mp ha''
    rw [pow_zero,pow_one] at hb
    have hb' : b ≠ 0 := by
      rintro rfl
      rw [zpow_zero] at hb
      exact hx (ht _ _ ha' hb.symm)
    apply hb'
    apply int_zero_of_prime_power_cast hp
    intro k
    obtain ⟨m,hm,hm'⟩ := (show ∃ m : ℕ, ¬ p ∣ m ∧ x^m ∈ A k from hmem k)
    obtain ⟨n,hn⟩ := mem_zpowers_iff.mp hm'
    have hpow : b * (m : ℤ) = ((p^k : ℕ) : ℤ) * n * (a : ℤ) := by
      apply (injective_zpow_iff_not_isOfFinOrder.mpr hi)
      dsimp only
      rw [zpow_mul,zpow_natCast,hb,zpow_mul,zpow_natCast,zpow_mul,zpow_natCast,hn,
        ← pow_mul,← pow_mul,Nat.mul_comm]
    have hu : IsUnit (m : ZMod (p^k)) := (ZMod.isUnit_iff_coprime _ _).mpr
      ((hp.coprime_iff_not_dvd.mpr hm).symm.pow_right _)
    apply hu.mul_right_cancel
    have hmod := congrArg (fun t : ℤ => (t : ZMod (p^k))) hpow
    simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul] at hmod
    rw [zero_mul]
    exact hmod
  obtain ⟨k,hk⟩ := he
  refine ⟨B k,Retraction.central_normal (sat_center hp ht (ha k)),
    sat_closed hp ht (ha k),?_,hk⟩
  intro hb
  have hz' : z^(p^k) ∈ B k := sat_le hp ht (ha k) (mem_zpowers _)
  rw [hb,mem_bot] at hz'
  exact hi (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,Nat.pow_pos hp.pos,hz'⟩)

end Parafree.Pro.Homology.Revised.Nil

end

/-!
## Separation by finite p-groups without invoking an embedding theorem
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Nil

open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] {p : ℕ}

/-- Among the normal subgroups closed under roots away from p and avoiding x,
choose a maximal one. -/
theorem maximal_avoiding (h : Pure G p) {x : G} (hx : x ≠ 1) :
    ∃ N : Subgroup G, N.Normal ∧ ClosedAtPrime N p ∧ x ∉ N ∧
      ∀ M : Subgroup G, M.Normal → ClosedAtPrime M p → x ∉ M → N ≤ M → M ≤ N := by
  classical
  let S : Set (Subgroup G) := {N | N.Normal ∧ ClosedAtPrime N p ∧ x ∉ N}
  have h0 : (⊥ : Subgroup G) ∈ S := ⟨inferInstance,fun y n hn hy =>
    mem_bot.mpr (h y n hn (mem_bot.mp hy)),fun he => hx (mem_bot.mp he)⟩
  have hc : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ A ∈ c, ∃ U ∈ S, ∀ B ∈ c, B ≤ U := by
    intro c hs hchain A hA
    let _ : Nonempty c := ⟨⟨A,hA⟩⟩
    let F (i : c) := i.val
    have hd : Directed (· ≤ ·) F := by
      intro i j
      rcases hchain.total i.property j.property with hij|hji
      · exact ⟨j,hij,le_rfl⟩
      exact ⟨i,le_rfl,hji⟩
    let U := ⨆ i : c, F i
    have hu (z : G) : z ∈ U ↔ ∃ i : c, z ∈ F i := mem_iSup_of_directed hd
    refine ⟨U,⟨?_,?_,?_⟩,fun B hb => le_iSup F (⟨B,hb⟩ : c)⟩
    · constructor
      intro y hy g
      obtain ⟨i,hi⟩ := (hu y).mp hy
      exact (hu _).mpr ⟨i,(hs i.property).1.conj_mem y hi g⟩
    · intro y n hn hy
      obtain ⟨i,hi⟩ := (hu _).mp hy
      exact (hu _).mpr ⟨i,(hs i.property).2.1 _ n hn hi⟩
    · intro e
      obtain ⟨i,hi⟩ := (hu _).mp e
      exact (hs i.property).2.2 hi
  obtain ⟨N,_,hN,hm⟩ := zorn_le_nonempty₀ S hc ⊥ h0
  exact ⟨N,hN.1,hN.2.1,hN.2.2,fun M h1 h2 h3 h4 => hm ⟨h1,h2,h3⟩ h4⟩

theorem residual_p [Group.FG G] [Group.IsNilpotent G] (hp : p.Prime)
    (h : Pure G p) : ResiduallyP G p := by
  intro x hx
  obtain ⟨N,hN,hc,hxN,hm⟩ := maximal_avoiding h hx
  let π := QuotientGroup.mk' N
  have hx' : π x ≠ 1 := fun e => hxN ((QuotientGroup.eq_one_iff _).mp e)
  have ht (z : G ⧸ N) (hz : z ∈ center (G ⧸ N)) : IsOfFinOrder z := by
    by_contra hi
    obtain ⟨B,hB,hb,hb',hy⟩ := isolate (π x) hx' hz hi hc.quotient hp
    have he : N ≤ B.comap π := (QuotientGroup.ker_mk' N).symm.le.trans
      (MonoidHom.ker_le_comap _ _)
    have hw := hm (B.comap π) inferInstance (hb.comap π) hy he
    apply hb'
    apply (eq_bot_iff_forall _).mpr
    intro y hby
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective N y
    exact (QuotientGroup.eq_one_iff _).mpr (hw hby)
  let _ := finite_of_center_torsion (G ⧸ N) ht
  exact ⟨_,inferInstance,inferInstance,hc.quotient.finite hp,π,hx'⟩

/-- The version with maps into arbitrary torsion-free nilpotent groups follows
by restricting each map to its finitely generated image. -/
def RTFN (G : Type) [Group G] : Prop :=
  ∀ x : G, x ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Group.IsNilpotent Q)
    (_ : ∀ (y : Q) (m : ℕ), 0 < m → y^m = 1 → y = 1) (f : G →* Q), f x ≠ 1

theorem RTFN.residually [Group.FG G] (h : RTFN G) (hp : p.Prime) : ResiduallyP G p := by
  intro x hx
  obtain ⟨Q,hQ,hq,ht,f,hf⟩ := h x hx
  have hpure : Pure f.range p := by
    intro y m hm hy
    by_contra he
    have hz : y.val ≠ 1 := fun hh => he (Subtype.ext hh)
    have hpos : 0 < m := Nat.pos_of_ne_zero (fun e => hm (e ▸ dvd_zero p))
    exact hz (ht y.val m hpos (congrArg Subtype.val hy))
  obtain ⟨B,hB,hb,hb',t,ht⟩ := residual_p hp hpure (f.rangeRestrict x)
    (fun he => hf (congrArg Subtype.val he))
  exact ⟨B,hB,hb,hb',t.comp f.rangeRestrict,ht⟩

end Parafree.Pro.Homology.Revised.Nil

end

/-!
## Theorem D and the stronger conclusion in all higher degrees
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised

open Genus

variable {G H : Type} [Group G] [Group H] {p r : ℕ}

theorem manyPrimes [Group.FG G] (h : Nil.RTFN G) : ManyPrimes G := by
  intro m
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (m+1)
  exact ⟨p,by omega,hpr,h.residually hpr⟩

/-- The quotient by γ₁ is trivial, hence can always be inserted in the family. -/
theorem same_of_succ
    (same : ∀ i : ℕ, Nonempty ((G ⧸ lowerCentral G (i+1)) ≃* (H ⧸ lowerCentral H (i+1)))) :
    Genus.Same G H := by
  intro i
  cases i with
  | succ n => exact same n
  | zero =>
    have hu (X : Type) [Group X] : Unique (X ⧸ lowerCentral X 0) := by
      refine ⟨⟨1⟩,fun x => ?_⟩
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral X 0) x
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_top a)
    let _ := hu G
    let _ := hu H
    exact ⟨MulEquiv.ofUnique⟩

/-- Theorem D. The nilpotent genus is unmarked and there is no condition on
torsion in either abelianization. -/
theorem theoremD [Group.FG G] [Group.FG H] (hg : Nil.RTFN G) (hh : Nil.RTFN H)
    (same : ∀ i : ℕ, Nonempty ((G ⧸ lowerCentral G (i+1)) ≃* (H ⧸ lowerCentral H (i+1)))) :
    Subsingleton (Surface.second ℤ G) ↔ Subsingleton (Surface.second ℤ H) :=
  many_iff (same_of_succ same) (manyPrimes hg) (manyPrimes hh)

/-- Only the target needs residual torsion-free nilpotence in the forward implication. -/
theorem theoremD_higher [Group.FG G] [Group.FG H] (hh : Nil.RTFN H)
    (same : Genus.Same G H) (h₂ : Subsingleton (Surface.second ℤ G)) :
    IntegralHomologyVanishes H :=
  same.vanishes (manyPrimes hh) h₂

end Parafree.Pro.Homology.Revised

end

/-!
## Lemma 2.4, first part and the annihilator of second homology
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Genus

open CategoryTheory CategoryTheory.Limits Relative Bounds Surface

variable {G H : Type} [Group G] [Group H] {p r : ℕ}
variable {U : Subgroup G} {a : ℕ} {χ : U →* Multiplicative ℤ}

theorem nonzero_rank (h : CountsPLifts.{0,0} G p r) (hp : p.Prime)
    [U.Normal] (hi : U.index = p ^ a) (hs : Function.Surjective χ) : 0 < r := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : U.FiniteIndex := Subgroup.finiteIndex_iff.mpr (hi ▸ pow_ne_zero a hp.ne_zero)
  by_contra! hle
  have ht (B : Type) [Group B] [Finite B] (hb : IsPGroup p B) (t : G →* B) (x : G) :
      t x = 1 := by
    have hc : Nat.card (G →* B) = 1 := by rw [h.card_hom B hb,Nat.eq_zero_of_le_zero hle,pow_zero]
    have hn := (Nat.card_eq_one_iff_unique.mp hc).1
    exact DFunLike.congr_fun (hn.elim t 1) x
  have hu : U = ⊤ := by
    apply top_unique
    intro x _
    exact (QuotientGroup.eq_one_iff (N := U) x).mp
      (ht _ (IsPGroup.of_card (n := a) (U.index_eq_card.symm.trans hi))
        (QuotientGroup.mk' U) x)
  subst U
  have hv : IsPGroup p (Cp p) := by
    have hl := cp_group p 1
    rw [pow_one] at hl
    exact hl
  obtain ⟨y,hy⟩ := exists_ne (1 : Cp p)
  obtain ⟨x,hx⟩ := cyclicReduction_surjective χ hs p y
  exact hy (hx.symm.trans (ht _ hv ((cyclicReduction χ p).comp
    (Subgroup.topEquiv (G := G)).symm.toMonoidHom) x.val))

theorem cyclic_group [Group.FG G] (h : CountsPLifts.{0,0} G p r) (hp : p.Prime)
    (hr : 0 < r) {φ : G →* Multiplicative ℤ}
    (hs : Function.Surjective φ) [IsFreeGroup φ.ker] : IntegralHomologyVanishes G := by
  let X : Subgroup G := ⊤
  let ψ := φ.comp X.subtype
  have hv : Function.Surjective ψ := hs.comp Subgroup.topEquiv.surjective
  let j : ψ.ker →* φ.ker :=
    (X.subtype.comp ψ.ker.subtype).codRestrict φ.ker (fun x => x.property)
  have hj : Function.Injective j := fun _ _ he =>
    Subtype.ext (Subtype.ext (congrArg (fun z : φ.ker => z.val) he))
  let _ : IsFreeGroup ψ.ker := IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hj).symm
  have hi : X.index = p^0 := by simp [X]
  have hc := controlled_cover h hp hr hi hv
  have hd : Nat.Coprime X.index X.index := by simp [X]
  exact (Bounds.coprime hd hc hc).homology

theorem lemma24_subgroup [Group.FG G] (h : CountsPLifts.{0,0} G p r) (hp : p.Prime)
    [U.Normal] (hi : U.index = p^a) (hs : Function.Surjective χ) [IsFreeGroup χ.ker] :
    Subsingleton (second ℤ U) := by
  let _ : U.FiniteIndex := Subgroup.finiteIndex_iff.mpr (hi ▸ pow_ne_zero a hp.ne_zero)
  exact unlift (cyclic_group (h.normal hp (nonzero_rank h hp hi hs) U hi)
    hp (Nat.add_pos_left Nat.one_pos _) hs)

open Cosets

theorem index_annihilates [U.Normal] [U.FiniteIndex]
    (h : Subsingleton (second ℤ U)) (x : second ℤ G) : U.index • x = 0 := by
  let _ := Fintype.ofFinite (G ⧸ U)
  let F := Cover.functor (projQ U) ℤ 2
  let _ := homology_additive ℤ G 2
  have he : norm ℤ (G ⧸ U) ≫ Cover.aug ℤ (G ⧸ U) =
      U.index • 𝟙 (Surface.trivial ℤ (G ⧸ U)) := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    rw [Rep.nsmul_hom]
    change (Cover.aug ℤ (G ⧸ U)).hom ((norm ℤ (G ⧸ U)).hom z) = U.index • z
    rw [norm_apply,map_sum]
    change ∑ q : G ⧸ U, (Cover.aug ℤ (G ⧸ U)).hom (MonoidAlgebra.single q (z : ℤ)) = U.index • (z : ℤ)
    refine (Finset.sum_congr (s₂ := Finset.univ) (g := fun _ => (z : ℤ)) rfl
      (fun q _ => Cosets.aug_single ℤ (G ⧸ U) q z)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,← U.index_eq_card]
  have hcomp := F.map_comp (norm ℤ (G ⧸ U)) (Cover.aug ℤ _)
  rw [he,Functor.map_nsmul,CategoryTheory.Functor.map_id] at hcomp
  have hu : F.map (norm ℤ (G ⧸ U)) x = 0 := by
    rw [← transfer_apply ℤ U x,show Cosets.transfer ℤ U x = 0 from Subsingleton.elim _ _,map_zero]
    rfl
  have hw : U.index • x = F.map (Cover.aug ℤ _) (F.map (norm ℤ (G ⧸ U)) x) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hcomp) x
  rw [hw,hu,map_zero]
  rfl

end Parafree.Pro.Homology.Revised.Genus

end

/-!
## The coefficient sequence and descent in Lemma 2.4
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Genus

open CategoryTheory CategoryTheory.Limits Surface groupHomology

variable {G H : Type} [Group G] [Group H] {p r : ℕ}
variable {U : Subgroup G} {a : ℕ} {χ : U →* Multiplicative ℤ}

set_option backward.isDefEq.respectTransparency false in
theorem prime_injective (hp : p.Prime)
    (h₃ : IsZero (groupHomology (Rep.trivial ℤ G (ZMod p)) 3)) :
    Function.Injective (fun x : second ℤ G => p • x) := by
  let A := Surface.trivial ℤ G
  let B := Rep.trivial ℤ G (ZMod p)
  let f : A ⟶ A := p • 𝟙 A
  let g : A ⟶ B := (Rep.trivialFunctor ℤ G).map
    (ModuleCat.ofHom (Coeff.overZ (Int.castAddHom (ZMod p))))
  have he (z : ℤ) : g.hom z = 0 ↔ ∃ x : ℤ, f.hom x = z := by
    change (z : ZMod p) = 0 ↔ ∃ x : ℤ, p • x = z
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd,nsmul_eq_mul,dvd_def,eq_comm]
  have hfg : f ≫ g = 0 := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    exact fun z => (he _).mpr ⟨z,rfl⟩
  let S := ShortComplex.mk f g hfg
  have hs : S.ShortExact := by
    refine @ShortComplex.ShortExact.mk _ _ _ S ?_ ?_ ?_
    · exact (Cover.exact_underlying S).mpr he
    · change Mono f
      rw [Rep.mono_iff_injective]
      exact nsmul_right_injective (M := ℤ) hp.ne_zero
    · change Epi g
      rw [Rep.epi_iff_surjective]
      exact ZMod.intCast_surjective
  let _ := homology_additive ℤ G 2
  have hm : Mono ((groupHomology.functor ℤ G 2).map (p • 𝟙 A)) :=
    (mapShortComplex₁_exact hs (show 2 + 1 = 3 from rfl)).mono_g_iff.mpr (h₃.eq_of_src _ _)
  rw [Functor.map_nsmul,CategoryTheory.Functor.map_id,ModuleCat.mono_iff_injective] at hm
  exact hm

/-- Lemma 2.4 in the finite-quotient formulation. The third homology is
computed as integral group homology with coefficients in the trivial Fp-module. -/
theorem lemma24 [Group.FG G] (h : CountsPLifts.{0,0} G p r) (hp : p.Prime)
    [U.Normal] (hi : U.index = p^a) (hs : Function.Surjective χ) [IsFreeGroup χ.ker] :
    Subsingleton (second ℤ U) ∧ (IsZero (groupHomology (Rep.trivial ℤ G (ZMod p)) 3) →
      Subsingleton (second ℤ G)) := by
  have hv := lemma24_subgroup h hp hi hs
  refine ⟨hv,fun h₃ => ?_⟩
  let _ : U.FiniteIndex := Subgroup.finiteIndex_iff.mpr (hi ▸ pow_ne_zero a hp.ne_zero)
  have he (x : second ℤ G) : p ^ a • x = 0 := hi ▸ index_annihilates hv x
  have ht (n : ℕ) (x : second ℤ G) (hx : p ^ n • x = 0) : x = 0 := by
    induction n with
    | zero => simpa only [pow_zero,one_smul] using hx
    | succ n ih =>
      rw [pow_succ',mul_smul] at hx
      exact ih (prime_injective hp h₃ (by simpa only [smul_zero] using hx))
  exact ⟨fun x y => (ht _ _ (he x)).trans (ht _ _ (he y)).symm⟩

theorem Data.second [Group.FG G] [Nontrivial G] (d : Data G p r)
    (h₃ : IsZero (groupHomology (Rep.trivial ℤ G (ZMod p)) 3)) :
    Subsingleton (Surface.second ℤ G) := by
  obtain ⟨U,hu,⟨a,ha⟩,χ,hχ,hf⟩ := d.cover
  exact (lemma24 d.lifts d.prime ha hχ).2 h₃

end Parafree.Pro.Homology.Revised.Genus

end
