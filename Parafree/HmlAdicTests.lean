module

public import Parafree.ProLift
public import Parafree.ProCharacters
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Finite tests for free pro-p groups, generalized from ProTests
-/

noncomputable section

namespace Parafree.Adic

universe u v w z

/-- An ambient family of continuous finite quotients. Only their kernels matter. -/
class Tests (F : Type u) [Group F] where
  valid : ∀ {Q : Type u} [Group Q], (F →* Q) → Prop
  trivial : valid (1 : F →* PUnit.{u+1})
  prod : ∀ {Q R : Type u} [Group Q] [Group R] {a : F →* Q} {b : F →* R},
    valid a → valid b → valid (a.prod b)

/-- A finite test is induced from a free group, and further tests on that
free group can be returned to the ambient group with simultaneous approximation.
The free group may depend on the given test even at infinite rank. -/
class FreeTests (p : ℕ) (F : Type u) [Group F] [Tests F] : Prop where
  separate : p.Prime → ∀ x : F, x ≠ 1 →
    ∃ (R : Type u) (_ : Group R) (_ : Finite R), IsPGroup p R ∧
      ∃ q : F →* R, Tests.valid q ∧ q x ≠ 1
  refine : p.Prime → ∀ {Q : Type u} [Group Q] [Finite Q] (q : F →* Q),
    IsPGroup p Q → Tests.valid q →
    ∃ (Z : Type u) (_ : Group Z) (_ : IsFreeGroup Z) (a : Z →* Q),
      ∀ {S : Type u} [Group S] [Finite S] (z : Z →* S), IsPGroup p S →
        ∃ w : F →* S, Tests.valid w ∧ ∀ x : F, ∃ g : Z, a g = q x ∧ z g = w x

variable {F G J : Type u} [Group F] [Tests F] [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

def OpenAt (p : ℕ) (e : G →* F) (H : Subgroup G) : Prop :=
  ∃ (R : Type u) (_ : Group R) (_ : Finite R), IsPGroup p R ∧
    ∃ f : F →* R, Tests.valid f ∧ (f.comp e).ker ≤ H

def Small (p : ℕ) (e : G →* F) (f : G →* B) : Prop :=
  OpenAt p e f.ker

def ClosedAt (p : ℕ) (e : G →* F) (H : Subgroup G) : Prop :=
  ∀ x ∉ H, ∃ U : Subgroup G, OpenAt p e U ∧ H ≤ U ∧ x ∉ U

variable {e : G →* F} {H L : Subgroup G} {f : G →* B} {g : G →* D}

theorem OpenAt.mono (h : OpenAt p e H) (hl : H ≤ L) : OpenAt p e L := by
  obtain ⟨R,hr,hf,hp,q,hq,hu⟩ := h
  exact ⟨R,hr,hf,hp,q,hq,hu.trans hl⟩

theorem OpenAt.finiteIndex (h : OpenAt p e H) : H.FiniteIndex := by
  obtain ⟨R,hr,hf,hp,q,hq,hu⟩ := h
  exact Subgroup.finiteIndex_of_le hu

theorem OpenAt.closed (h : OpenAt p e H) : ClosedAt p e H :=
  fun _ hx => ⟨_,h,le_rfl,hx⟩

theorem OpenAt.comap (h : OpenAt p e H) (t : J →* G) :
    OpenAt p (e.comp t) (H.comap t) := by
  obtain ⟨R,hr,hf,hp,q,hq,hu⟩ := h
  exact ⟨R,hr,hf,hp,q,hq,fun _ hx => hu hx⟩

theorem OpenAt.map_subtype {U : Subgroup H} (h : OpenAt p e H)
    (hu : OpenAt p (e.comp H.subtype) U) : OpenAt p e (U.map H.subtype) := by
  obtain ⟨R,hr,hf,hp,a,ha,hl⟩ := h
  obtain ⟨S,hs,hg,ht,b,hb,hb'⟩ := hu
  have hc : IsPGroup p (R × S) := by
    intro x
    obtain ⟨n,hn⟩ := hp x.1
    obtain ⟨m,hm⟩ := ht x.2
    exact ⟨n+m,Prod.ext (by change x.1 ^ p ^ (n+m) = 1;rw [pow_add,pow_mul,hn,one_pow])
      (by change x.2 ^ p ^ (n+m) = 1;rw [add_comm,pow_add,pow_mul,hm,one_pow])⟩
  refine ⟨_,inferInstance,inferInstance,hc,a.prod b,Tests.prod ha hb,?_⟩
  intro x hx
  have h₁ : x ∈ H := hl (show a (e x) = 1 from congrArg Prod.fst (MonoidHom.mem_ker.mp hx))
  exact Subgroup.mem_map.mpr ⟨⟨x,h₁⟩,hb' (congrArg Prod.snd (MonoidHom.mem_ker.mp hx)),rfl⟩

theorem OpenAt.inf (h : OpenAt p e H) (hl : OpenAt p e L) : OpenAt p e (H ⊓ L) := by
  apply (h.map_subtype (hl.comap H.subtype)).mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x.property,hx⟩

theorem open_top (e : G →* F) (p : ℕ) : OpenAt p e ⊤ := by
  refine ⟨PUnit.{u+1},inferInstance,inferInstance,fun _ => ⟨0,Subsingleton.elim _ _⟩,
    1,Tests.trivial,le_top⟩

theorem open_iInf {I : Type z} [Finite I] {U : I → Subgroup G}
    (h : ∀ i, OpenAt p e (U i)) : OpenAt p e (⨅ i, U i) := by
  classical
  let _ := Fintype.ofFinite I
  have ht (s : Finset I) : OpenAt p e (⨅ i ∈ s, U i) := by
    induction s using Finset.induction_on with
    | empty => simpa using open_top e p
    | @insert i s hi ih => exact ((h i).inf ih).mono (by
        intro x hx
        rw [Subgroup.mem_iInf]
        intro j
        rw [Subgroup.mem_iInf]
        intro hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hx.1
        exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx.2 j) hj)
  simpa using ht Finset.univ

theorem Small.openAt (h : Small p e f) : OpenAt p e f.ker := h

theorem Small.comp (h : Small p e f) (t : B →* D) : Small p e (t.comp f) :=
  h.openAt.mono (fun x hx => MonoidHom.mem_ker.mpr (by
    rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one]))

theorem Small.pre (h : Small p e f) (t : J →* G) : Small p (e.comp t) (f.comp t) :=
  h.openAt.comap t

theorem Small.prod (h : Small p e f) (k : Small p e g) : Small p e (f.prod g) :=
  by rw [Small,MonoidHom.ker_prod];exact h.openAt.inf k.openAt

theorem Small.of_ker (h : Small p e f) (hk : f.ker ≤ g.ker) : Small p e g :=
  h.openAt.mono hk

theorem OpenAt.sub (h : OpenAt p e H) (L : Subgroup G) :
    OpenAt p (e.comp L.subtype) (H.subgroupOf L) := h.comap _

theorem Small.restrict {H : Subgroup B} (h : Small p e f) (hf : ∀ x, f x ∈ H) :
    Small p e (f.codRestrict H hf) :=
  h.of_ker (fun _ hx => Subtype.ext (MonoidHom.mem_ker.mp hx))

theorem small_test {R : Type u} [Group R] [Finite R] (hq : IsPGroup p R)
    {q : F →* R} (h : Tests.valid q) (e : G →* F) : Small p e (q.comp e) :=
  ⟨R,inferInstance,inferInstance,hq,q,h,le_rfl⟩

theorem small_residual [FreeTests p F] (he : Function.Injective e) (hp : p.Prime) {x : G} (hx : x ≠ 1) :
    ∃ (R : Type u) (_ : Group R) (_ : Finite R), IsPGroup p R ∧
      ∃ q : G →* R, Small p e q ∧ q x ≠ 1 := by
  obtain ⟨B,hB,hf,ht,f,hg,h⟩ := FreeTests.separate hp (e x) (fun h =>
    hx (he (h.trans (map_one _).symm)))
  exact ⟨_,inferInstance,inferInstance,ht,_,small_test ht hg e,h⟩

end Parafree.Adic

end

/-!
## Open quotients and lifting via Pro.wreath_refine
-/

noncomputable section

namespace Parafree.Adic

universe u v w z

variable {F G J : Type u} [Group F] [Tests F] [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

open Pro (through free_lift wreath_refine)

variable {H : Subgroup G} {e : G →* F}

theorem OpenAt.quotient [H.Normal] (h : OpenAt p e H) :
    IsPGroup p (G ⧸ H) := by
  obtain ⟨R,hr,hf,hp,q,hq,hu⟩ := h
  let a := q.comp e
  have hk : a.ker ≤ (QuotientGroup.mk' H).ker := by
    rw [QuotientGroup.ker_mk'];exact hu
  obtain ⟨k,_,he⟩ := through a (QuotientGroup.mk' H) a.range.subtype hk
    (fun x => x.property)
  refine (hp.to_subgroup a.range).of_surjective k (fun y => ?_)
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H y
  exact ⟨a.rangeRestrict x,he _ _ rfl⟩

theorem OpenAt.pindex [H.Normal] (hp : p.Prime) (h : OpenAt p e H) :
    ∃ b : ℕ, H.index = p ^ b := by
  let _ := h.finiteIndex
  let _ : Fact p.Prime := ⟨hp⟩
  rw [H.index_eq_card]
  exact h.quotient.exists_card_eq

theorem OpenAt.conjugate (h : OpenAt p e H) (t : G) :
    OpenAt p e (H.comap (MulAut.conj t).toMonoidHom) := by
  obtain ⟨R,hr,hf,hp,q,hq,hu⟩ := h
  exact ⟨R,hr,hf,hp,q,hq,fun x hx => hu ((q.comp e).normal_ker.conj_mem x hx t)⟩

theorem OpenAt.normal_refine (h : OpenAt p e H) :
    ∃ U : Subgroup G, OpenAt p e U ∧ U.Normal ∧ U ≤ H := by
  obtain ⟨R,hr,hf,hp,q,hq,hu⟩ := h
  exact ⟨_,small_test hp hq e,inferInstance,hu⟩

variable {e : G →* F} {f : G →* B}

/-- Pull the finite problem back to a subgroup of the actual free group. The
wreath product gives a finite p-group test on the whole group retaining the lift.
Simultaneous approximation in two finite images then defines a lift on G. -/
theorem Small.lift [FreeTests p F] [Finite D] (h : Small p e f) (hp : p.Prime) (hd : IsPGroup p D)
    (π : D →* B) (hs : Function.Surjective π) :
    ∃ k : G →* D, Small p e k ∧ π.comp k = f := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨R,hr,hf,hR,q,hq,hk⟩ := h
  obtain ⟨Z,hZ,hfree,a,ha'⟩ := FreeTests.refine hp q hR hq
  let b := q.comp e
  let U := b.range.comap a
  obtain ⟨l,_,hl⟩ := through b f (a.comp U.subtype) hk (fun x => x.property)
  obtain ⟨t,ht⟩ := free_lift π hs l
  obtain ⟨S,hs',hsf,hS,z,hz⟩ := wreath_refine hp hR hd a U (MonoidHom.ker_le_comap _ _) t
  obtain ⟨w,hw,hw'⟩ := ha' z hS
  have ha (x : G) : ∃ u : U, a u.val = b x ∧ z u.val = w (e x) := by
    obtain ⟨v,h₁,h₂⟩ := hw' (e x)
    exact ⟨⟨v,MonoidHom.mem_range.mpr ⟨x,h₁.symm⟩⟩,h₁,h₂⟩
  obtain ⟨k,hk',he⟩ := through (z.comp U.subtype) t (w.comp e) hz
    (fun x => (ha x).imp fun _ h => h.2)
  refine ⟨k,(small_test hS hw e).of_ker hk',MonoidHom.ext fun x => ?_⟩
  obtain ⟨u,hu,hu'⟩ := ha x
  rw [MonoidHom.comp_apply,he _ _ hu',← MonoidHom.comp_apply,ht]
  exact hl _ _ hu.symm

end Parafree.Adic

end

/-!
## Continuous characters, saturation and an integral coordinate system (generalizing ProCharacters)
-/

noncomputable section

namespace Parafree.Adic

universe u v w z

variable {F G J : Type u} [Group F] [Tests F] [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

variable {e : G →* F}

def testKernel (e : G →* F) (p m : ℕ) : Subgroup G :=
  ⨅ f : {f : G →* Cp m // Small p e f}, f.val.ker

def fullKernel (e : G →* F) (p : ℕ) : Subgroup G :=
  ⨅ n, testKernel e p (p^n)

instance (e : G →* F) (p m : ℕ) : (testKernel e p m).Normal :=
  Subgroup.normal_iInf_normal fun _ => inferInstance

instance (e : G →* F) (p : ℕ) : (fullKernel e p).Normal :=
  Subgroup.normal_iInf_normal fun _ => inferInstance

theorem mem_testKernel {x : G} {m : ℕ} : x ∈ testKernel e p m ↔
    ∀ f : G →* Cp m, Small p e f → f x = 1 := by
  rw [testKernel,Subgroup.mem_iInf]
  exact ⟨fun h f hf => h ⟨f,hf⟩,fun h f => h f.val f.property⟩

theorem mem_fullKernel {x : G} : x ∈ fullKernel e p ↔
    ∀ n : ℕ, ∀ f : G →* Cp (p^n), Small p e f → f x = 1 := by
  simp only [fullKernel,Subgroup.mem_iInf,mem_testKernel]

theorem full_le_test (e : G →* F) (p : ℕ) : fullKernel e p ≤ testKernel e p p := by
  have h : fullKernel e p ≤ testKernel e p (p^1) := iInf_le _ 1
  rwa [pow_one] at h

theorem open_testKernel [Group.FG G] (e : G →* F) (p m : ℕ) [NeZero m] :
    OpenAt p e (testKernel e p m) := by
  let _ : Finite (G →* Cp m) := finite_hom_of_fg
  exact open_iInf fun f => f.property

theorem closed_fullKernel [Group.FG G] (hp : p.Prime) (e : G →* F) :
    ClosedAt p e (fullKernel e p) := by
  intro x hx
  rw [fullKernel,Subgroup.mem_iInf] at hx
  obtain ⟨n,hn⟩ := not_forall.mp hx
  let _ : NeZero (p^n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact ⟨_,open_testKernel e p (p^n),iInf_le _ n,hn⟩

open Pro (cp_group)

theorem full_root_p [FreeTests p F] (hp : p.Prime) {x : G} (hx : x^p ∈ fullKernel e p) :
    x ∈ fullKernel e p := by
  rw [mem_fullKernel] at hx ⊢
  intro k f hf
  let _ : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let d : p^k ∣ p^(k+1) := pow_dvd_pow p (Nat.le_succ k)
  let r := ZMod.castHom d (ZMod (p^k))
  let π := AddMonoidHom.toMultiplicative r.toAddMonoidHom
  have hs : Function.Surjective π := by
    intro y
    obtain ⟨v,hv⟩ := ZMod.castHom_surjective d y.toAdd
    exact ⟨Multiplicative.ofAdd v,congrArg Multiplicative.ofAdd hv⟩
  obtain ⟨l,hl,he⟩ := hf.lift hp (cp_group p (k+1)) π hs
  have hm := hx _ l hl
  rw [map_pow] at hm
  let z := (l x).toAdd
  have hz : p • z = 0 := (toAdd_pow (l x) p).symm.trans (congrArg Multiplicative.toAdd hm)
  rw [nsmul_eq_mul,← ZMod.natCast_zmod_val z,← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff] at hz
  rw [← he]
  apply Multiplicative.toAdd.injective
  change r z = 0
  rw [← ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left hp.pos (dvd_trans (dvd_of_eq (pow_succ' p k).symm) hz)

theorem full_root [FreeTests p F] (hp : p.Prime) {x : G} {n : ℕ} (hn : 0 < n)
    (hx : x^n ∈ fullKernel e p) : x ∈ fullKernel e p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
      rw [mul_comm,pow_mul] at hx
      exact ih m (by have := Nat.mul_le_mul_right m hp.two_le; omega) hm (full_root_p hp hx)
    rw [mem_fullKernel] at hx ⊢
    intro k f hf
    apply ((cp_group p k).powEquiv (hp.coprime_iff_not_dvd.mpr hd)).injective
    rw [IsPGroup.powEquiv_apply,IsPGroup.powEquiv_apply,one_pow,← map_pow]
    exact hx k f hf

theorem full_abelian (e : G →* F) (p : ℕ) :
    IsMulCommutative (G ⧸ fullKernel e p) := by
  apply Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
  rw [commutator,Subgroup.commutator_le]
  intro x _ y _
  rw [mem_fullKernel]
  intro n f _
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]

theorem full_free [FreeTests p F] [Group.FG G] (hp : p.Prime) (e : G →* F) :
    ∃ r : ℕ, Nonempty ((G ⧸ fullKernel e p) ≃* Multiplicative (Fin r → ℤ)) := by
  let Y := G ⧸ fullKernel e p
  have hc : commutator Y = ⊥ := (commutator_eq_bot_iff _).mpr (full_abelian e p)
  have ht : rationalKernel Y = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro y hy
    obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
      ((mem_rationalKernel_iff_torsion y).mp hy)
    rw [← ab_pow,ab_eq_zero_iff,hc,Subgroup.mem_bot] at he
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (fullKernel e p) y
    rw [← hx,← map_pow] at he
    rw [← hx]
    exact (QuotientGroup.eq_one_iff _).mpr (full_root hp hn ((QuotientGroup.eq_one_iff _).mp he))
  obtain ⟨n,ι,hι,d,hd,⟨E⟩⟩ := ab_decomposition (G := Y)
  let _ : ∀ i, NeZero (d i) := fun i => ⟨hd i⟩
  exact ⟨n,⟨MulEquiv.ofBijective (freeProjection E)
    ⟨(MonoidHom.ker_eq_bot_iff _).mp ((freeProjection_ker E).trans ht),freeProjection_surjective E⟩⟩⟩

end Parafree.Adic

end
