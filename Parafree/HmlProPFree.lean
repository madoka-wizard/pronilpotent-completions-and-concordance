module

public import Parafree.ProCovers
public import Parafree.Chain
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Parafree.ModAb
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Parafree.RationalTower
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The ambient mod-p derived series in finite rank
-/

noncomputable section

namespace Parafree.Pro.Homology.Frattini

universe u v

variable {α G : Type u} [Group G] {Q : Type v} [Group Q] {p : ℕ}

abbrev ambient (α : Type u) (p i : ℕ) := pSeries (P α) p i

theorem finite_level [Finite α] [Finite Q] (hp : p.Prime) (hq : IsPGroup p Q)
    (t : P α →* Q) : FiniteLevel t := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := hq.isNilpotent
  obtain ⟨n,hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp
    (inferInstance : Group.IsNilpotent Q)
  exact ⟨n,by rw [fg_proj_ker]; exact lowerCentral_le_ker _ hn⟩

theorem finite_maps [Finite α] [Finite Q] (hp : p.Prime) (hq : IsPGroup p Q) :
    Finite (P α →* Q) := by
  let _ : Finite (FreeGroup α →* Q) := finite_hom_of_fg
  exact Finite.of_injective (fun t : P α →* Q => t.comp (unit _))
    (fun t w h => (finite_level hp hq t).ext (finite_level hp hq w)
      fun x => DFunLike.congr_fun h x)

variable [Finite α] {H : Subgroup (P α)} [H.Normal]
  (hp : p.Prime) (h : OpenAt p (MonoidHom.id _) H)

include hp h in
theorem finite_char : Finite (H →* Cp p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := h.finiteIndex
  have hc : IsPGroup p (Cp p) := by
    exact Eq.mp (congrArg (fun m => IsPGroup p (Cp m)) (pow_one p)) (cp_group p 1)
  let _ : Finite (P α →* Cp p ≀ᵣ (P α ⧸ H)) := finite_maps hp (Wreath.isPGroup hc h.quotient)
  let s := Wreath.Transversal.choose H
  apply Finite.of_injective (fun t : H →* Cp p => s.induce t 1)
  intro t w he
  apply MonoidHom.ext
  intro x
  have hu := congrArg (fun z : Cp p ≀ᵣ (P α ⧸ H) => z.left 1) (DFunLike.congr_fun he x.val)
  simpa [s.loop_subgroup x] using hu

include hp h in
theorem small_char (t : H →* Cp p) : Small p H.subtype t := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := h.finiteIndex
  have hc : IsPGroup p (Cp p) := by
    exact Eq.mp (congrArg (fun m => IsPGroup p (Cp m)) (pow_one p)) (cp_group p 1)
  obtain ⟨R,hr,hf,hR,w,hw⟩ := wreath_refine hp h.quotient hc (QuotientGroup.mk' H)
    H (QuotientGroup.ker_mk' H).le t
  exact (small_test hR (finite_level hp hR w) H.subtype).of_ker hw

include hp h in
theorem open_next : OpenAt p (MonoidHom.id _) (pStep p H) := by
  let _ := finite_char hp h
  apply h.map_subtype
  have he : (evaluateAll H p).ker = ⨅ t : H →* Cp p, t.ker := by
    ext x
    rw [Subgroup.mem_iInf,MonoidHom.mem_ker]
    exact ⟨fun h t => congrFun h t,fun h => funext fun t => h t⟩
  rw [he]
  exact open_iInf fun t => small_char hp h t

include hp in
theorem open_ambient (α : Type u) [Finite α] (i : ℕ) :
    OpenAt p (MonoidHom.id _) (ambient α p i) := by
  induction i with
  | zero => exact open_top _ _
  | succ i ih => exact open_next hp ih

abbrev stage (e : G →* P α) (p i : ℕ) := (ambient α p i).comap e

include hp in
theorem open_stage (e : G →* P α) (i : ℕ) :
    OpenAt p e (stage e p i) := (open_ambient hp α i).comap e

omit [Finite α] in
include hp in
theorem cofinal {e : G →* P α} {U : Subgroup G} (hU : OpenAt p e U) :
    ∃ i, stage e p i ≤ U := by
  obtain ⟨R,hr,hf,hR,q,hq,hk⟩ := hU
  obtain ⟨i,hi⟩ := pSeries_le_ker hp hR q
  exact ⟨i,fun x hx => hk (hi hx)⟩

end Parafree.Pro.Homology.Frattini

end

/-!
## Identifying the ambient chain with the finite Frattini quotients of the free group
-/

noncomputable section

namespace Parafree.Pro.Homology.Frattini

universe u v

variable {α G : Type u} [Group G] {Q : Type v} [Group Q] {p : ℕ}


variable [Finite α] (hp : p.Prime)

abbrev src (α : Type u) (p i : ℕ) := pSeries (FreeGroup α) p i

include hp in
theorem extend_character (i : ℕ)
    (hi : (ambient α p i).comap (unit _) = src α p i) (f : src α p i →* Cp p) :
    ∃ t : ambient α p i →* Cp p, ∀ x : src α p i,
      t ⟨unit _ x.val,pSeries_functorial p (unit _) i x.property⟩ = f x := by
  let _ : Fact p.Prime := ⟨hp⟩
  let F := FreeGroup α
  let U := src α p i
  let V := ambient α p i
  let a := QuotientGroup.mk' U
  have hc : IsPGroup p (Cp p) := Eq.mp (congrArg (fun m => IsPGroup p (Cp m)) (pow_one p)) (cp_group p 1)
  obtain ⟨b,hb⟩ := pfinite (G := F) hp i
  let _ : U.FiniteIndex := Subgroup.finiteIndex_iff.mpr (hb ▸ pow_ne_zero b hp.ne_zero)
  have hu : IsPGroup p (F ⧸ U) := IsPGroup.of_card (U.index_eq_card.symm.trans hb)
  obtain ⟨R,hr,hf,hR,w,hw⟩ := wreath_refine hp hu hc a U (QuotientGroup.ker_mk' U).le f
  let _ := hR.isNilpotent
  obtain ⟨k,hk,hk'⟩ := extend_nil w
  have hv := open_ambient hp α i
  let _ := hv.finiteIndex
  let q := QuotientGroup.mk' V
  have hq := finite_level hp hv.quotient q
  have he (x : V) : ∃ y : U, w y.val = k x.val := by
    obtain ⟨u,hu'⟩ := (hk.prod hq).range x.val
    have hu₁ : k (unit _ u) = k x.val := congrArg Prod.fst hu'
    have hu₂ : q (unit _ u) = q x.val := congrArg Prod.snd hu'
    have hmem : unit _ u ∈ V := (QuotientGroup.eq_one_iff _).mp
      (hu₂.trans ((QuotientGroup.eq_one_iff _).mpr x.property))
    exact ⟨⟨u,show u ∈ src α p i by rw [← hi]; exact hmem⟩,(hk' u).symm.trans hu₁⟩
  obtain ⟨t,_,ht⟩ := through (w.comp U.subtype) f (k.comp V.subtype) hw he
  exact ⟨t,fun x => ht _ x (hk' x.val).symm⟩

include hp in
theorem comap_unit (α : Type u) [Finite α] (i : ℕ) :
    (ambient α p i).comap (unit _) = src α p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    refine le_antisymm ?_ (pSeries_functorial _ _ _)
    intro x hx
    obtain ⟨hu,hf⟩ := mem_pStep.mp (show unit _ x ∈ pStep p (ambient α p i) from hx)
    have hv : x ∈ src α p i := by rw [← ih]; exact hu
    refine mem_pStep.mpr ⟨hv,fun f => ?_⟩
    obtain ⟨t,ht⟩ := extend_character hp i ih f
    exact (ht ⟨x,hv⟩).symm.trans (hf t)

include hp in
theorem quotient (α : Type u) [Finite α] (i : ℕ) :
    ∃ h : (FreeGroup α ⧸ src α p i) ≃* (P α ⧸ ambient α p i),
      ∀ x, h (QuotientGroup.mk' _ x) = QuotientGroup.mk' _ (unit _ x) := by
  have hu := open_ambient hp α i
  let V := ambient α p i
  let _ : V.FiniteIndex := hu.finiteIndex
  let q := QuotientGroup.mk' V
  let a := q.comp (unit (FreeGroup α))
  have hs : Function.Surjective a := by
    intro y
    obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective V y
    exact (finite_level hp hu.quotient q).range w
  have he : a.ker = src α p i := by
    rw [← comap_unit hp α i]
    ext x
    exact QuotientGroup.eq_one_iff _
  let f := QuotientGroup.lift (src α p i) a he.ge
  refine ⟨MulEquiv.ofBijective f ⟨?_,?_⟩,fun _ => rfl⟩
  · intro x y h
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (src α p i) x
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (src α p i) y
    exact eq_on_fibers (a := a) (b := QuotientGroup.mk' (src α p i))
      (by rw [he,QuotientGroup.ker_mk']) h
  · intro y
    obtain ⟨u,rfl⟩ := hs y
    exact ⟨QuotientGroup.mk' _ u,rfl⟩

end Parafree.Pro.Homology.Frattini

end

/-!
## Rational separation for the intersections with the ambient Frattini subgroups
-/

noncomputable section

namespace Parafree.Pro.Homology.Frattini

universe u

variable {α G : Type u} [Group G] {e : G →* P α} {p : ℕ}

theorem descending (e : G →* P α) (p : ℕ) : Antitone (stage e p) :=
  fun _ _ h => Subgroup.comap_mono (pSeries_antitone _ _ h)

variable [Finite α] (hp : p.Prime)

include hp in
theorem index (e : G →* P α) (i : ℕ) : ∃ a : ℕ, (stage e p i).index = p^a :=
  (open_stage hp e i).pindex hp

include hp in
theorem rational [Group.FG G] (e : G →* P α) (i : ℕ) :
    (rationalKernel (stage e p i)).map (stage e p i).subtype ≤ stage e p (i+1) := by
  let U := stage e p i
  let V := ambient α p i
  let _ : U.FiniteIndex := (open_stage hp e i).finiteIndex
  let b := e.comp U.subtype
  let t : U →* V := b.codRestrict V (fun y => y.property)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    ((mem_rationalKernel_iff_torsion x).mp hx)
  rw [← ab_pow,ab_eq_zero_iff] at he
  have hc : commutator U ≤ fullKernel b p :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp (full_abelian b p)
  have ht := full_le_test b p (full_root hp hn (hc he))
  change e x.val ∈ pStep p V
  refine mem_pStep.mpr ⟨x.property,fun φ => ?_⟩
  exact mem_testKernel.mp ht (φ.comp t) ((small_char hp (open_ambient hp α i) φ).pre t)

include hp in
theorem chain [Group.FG G] (he : Function.Injective e) : IsRFRSChain (stage e p) := by
  refine ⟨rfl,descending e p,fun i => inferInstance,
    fun i => (open_stage hp e i).finiteIndex,?_,rational hp e⟩
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have hy : e x ∈ ⨅ i, ambient α p i := Subgroup.mem_iInf.mpr fun i => Subgroup.mem_iInf.mp hx i
  rw [show (⨅ i, ambient α p i) = ⊥ from (residual α p hp).iInf_pSeries hp,
    Subgroup.mem_bot] at hy
  exact he (hy.trans (map_one e).symm)

end Parafree.Pro.Homology.Frattini

end

/-!
## Free kernels on all sufficiently deep levels of the ambient filtration
-/

noncomputable section

namespace Parafree.Pro.Homology.Frattini

universe u

variable {α G : Type u} [Group G] {e : G →* P α} {p : ℕ}

open Fractions

theorem restrict_character {V H : Subgroup G} (h : V ≤ H) [V.FiniteIndex]
    (χ : H →* Multiplicative ℤ) (hs : Function.Surjective χ) [IsFreeGroup χ.ker] :
    ∃ φ : V →* Multiplicative ℤ, Function.Surjective φ ∧ IsFreeGroup φ.ker := by
  let f := χ.comp (Subgroup.inclusion h)
  have hn : ¬ ∀ x, f x = 1 := by
    intro ht
    obtain ⟨x,hx⟩ := hs (Multiplicative.ofAdd 1)
    obtain ⟨n,hn,_,hv⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.finiteIndex_iff.mp (inferInstance : V.FiniteIndex)) x.val
    have hu : χ (x^n) = 1 := ht ⟨x.val^n,hv⟩
    rw [map_pow,hx] at hu
    have h₀ := congrArg Multiplicative.toAdd hu
    rw [toAdd_pow,toAdd_one] at h₀
    change n • (1 : ℤ) = 0 at h₀
    rw [nsmul_eq_mul,mul_one] at h₀
    omega
  let t : f.ker →* χ.ker := ((Subgroup.inclusion h).comp f.ker.subtype).codRestrict χ.ker
    (fun x => x.property)
  have hi : Function.Injective t := fun x y he =>
    Subtype.ext (Subgroup.inclusion_injective h (congrArg Subtype.val he))
  have hf : IsFreeGroup f.ker := IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hi).symm
  obtain ⟨φ,⟨s⟩,he⟩ := Coherence.normalize f hn
  exact ⟨φ,s.surjective,he.symm ▸ hf⟩

theorem local_stage [Finite α] [Group.FG G] [Nontrivial G] (he : Function.Injective e)
    (hp : p.Prime) : ∃ i, ∀ n ≥ i,
      ∃ χ : stage e p n →* Multiplicative ℤ, Function.Surjective χ ∧ IsFreeGroup χ.ker := by
  obtain ⟨M,hM⟩ := finite_model he hp
  obtain ⟨T,hs,ht⟩ := hM.system
  obtain ⟨A⟩ := hM.family
  obtain ⟨m,L,⟨R⟩⟩ := prepare hs A
  obtain ⟨i,hi⟩ := cofinal hp (ht m)
  let _ := kernel_free he R
  refine ⟨i,fun n hn => ?_⟩
  let _ := (open_stage hp e n).finiteIndex
  exact restrict_character ((descending e p hn).trans hi) L.W.char (L.W.surjective L.onto)

end Parafree.Pro.Homology.Frattini

end

/-!
## A coordinate model of the free pro-p group and its finite universal property
-/

noncomputable section

namespace Parafree.Pro.Homology.ProP

universe u v

open Frattini

variable {α : Type u} {p : ℕ} {R : Type v} [Group R]

abbrev Term (α : Type u) (p n : ℕ) := FreeGroup α ⧸ src α p n

def restrictTerm (α : Type u) (p : ℕ) {i j : ℕ} (h : i ≤ j) :
    Term α p j →* Term α p i :=
  QuotientGroup.lift (src α p j) (QuotientGroup.mk' _) (by
    rw [QuotientGroup.ker_mk']
    exact pSeries_antitone _ _ h)

def points (α : Type u) (p : ℕ) : Subgroup ((n : ℕ) → Term α p n) where
  carrier := {x | ∀ i j (h : i ≤ j), restrictTerm α p h (x j) = x i}
  one_mem' := fun _ _ _ => map_one _
  mul_mem' {x y} hx hy i j h := by
    change restrictTerm α p h (x j * y j) = x i * y i
    rw [map_mul,hx _ _ h,hy _ _ h]
  inv_mem' {x} hx i j h := by
    change restrictTerm α p h (x j)⁻¹ = (x i)⁻¹
    rw [map_inv,hx _ _ h]

abbrev Free (α : Type u) (p : ℕ) := ↥(points α p)

def coord (α : Type u) (p i : ℕ) : Free α p →* Term α p i where
  toFun x := x.val i
  map_mul' _ _ := rfl
  map_one' := rfl

def incl (α : Type u) (p : ℕ) : FreeGroup α →* Free α p where
  toFun g := ⟨fun _ => QuotientGroup.mk' _ g,fun _ _ _ => rfl⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)

abbrev level (α : Type u) (p i : ℕ) := (coord α p i).ker

theorem mem_level (i : ℕ) (g : FreeGroup α) :
    incl α p g ∈ level α p i ↔ g ∈ src α p i := QuotientGroup.eq_one_iff _

theorem approx (x : Free α p) (n : ℕ) :
    ∃ g : FreeGroup α, ∀ i ≤ n, coord α p i x = coord α p i (incl α p g) := by
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (src α p n) (x.val n)
  refine ⟨g,fun i hi => ?_⟩
  change x.val i = QuotientGroup.mk' _ g
  rw [← x.property _ _ hi,← hg]
  rfl

def ContinuousAtOne (t : Free α p →* R) : Prop := ∃ i, level α p i ≤ t.ker

theorem universal [Finite R] (hp : p.Prime) (hr : IsPGroup p R) (t : FreeGroup α →* R) :
    ∃! k : Free α p →* R, ContinuousAtOne k ∧ k.comp (incl α p) = t := by
  obtain ⟨i,hi⟩ := pSeries_le_ker hp hr t
  let a := QuotientGroup.lift (src α p i) t hi
  let k := a.comp (coord α p i)
  refine ⟨k,⟨⟨i,fun x hx => ?_⟩,rfl⟩,?_⟩
  · change a (coord α p i x) = 1
    rw [show coord α p i x = 1 from hx,map_one]
  rintro f ⟨⟨j,hj⟩,he⟩
  apply MonoidHom.ext
  intro x
  obtain ⟨g,hg⟩ := approx x (max i j)
  exact (eq_on_fibers hj (hg j (le_max_right _ _))).trans
    ((DFunLike.congr_fun he g).trans (congrArg a (hg i (le_max_left _ _))).symm)

theorem term_finite [Finite α] (hp : p.Prime) (i : ℕ) :
    Finite (Term α p i) ∧ IsPGroup p (Term α p i) := by
  obtain ⟨b,hb⟩ := pfinite (G := FreeGroup α) hp i
  let _ : (src α p i).FiniteIndex := Subgroup.finiteIndex_iff.mpr (hb ▸ pow_ne_zero b hp.ne_zero)
  exact ⟨inferInstance,IsPGroup.of_card ((src α p i).index_eq_card.symm.trans hb)⟩

end Parafree.Pro.Homology.ProP

end

/-!
## The canonical inclusion into the free pro-p group and its inverse-image filtration
-/

noncomputable section

namespace Parafree.Pro.Homology.ProP

universe u

open Frattini

variable {α G : Type u} [Group G] {p : ℕ} [Finite α]

theorem realization (α : Type u) [Finite α] (hp : p.Prime) :
    ∃ b : P α →* Free α p, Function.Injective b ∧ b.comp (unit _) = incl α p ∧
      ∀ i, (level α p i).comap b = ambient α p i := by
  choose h hh using quotient hp α
  let t (i : ℕ) := (h i).symm.toMonoidHom.comp (QuotientGroup.mk' (ambient α p i))
  have ht (i : ℕ) (g : FreeGroup α) :
      t i (unit _ g) = QuotientGroup.mk' (src α p i) g := by
    change (h i).symm (QuotientGroup.mk' _ (unit _ g)) = _
    rw [← hh,(h i).symm_apply_apply]
  have hc (i : ℕ) : FiniteLevel (t i) := by
    obtain ⟨hf,hp'⟩ := term_finite (α := α) hp i
    exact finite_level hp hp' (t i)
  have he (i j : ℕ) (hij : i ≤ j) :
      (restrictTerm α p hij).comp (t j) = t i := by
    apply ((hc j).comp _).ext (hc i)
    intro x
    rw [MonoidHom.comp_apply,ht,ht]
    rfl
  let b : P α →* Free α p :=
    { toFun := fun x => ⟨fun i => t i x,fun i j hij => DFunLike.congr_fun (he i j hij) x⟩
      map_one' := Subtype.ext (funext fun i => map_one (t i))
      map_mul' := fun x y => Subtype.ext (funext fun i => map_mul (t i) x y) }
  have hk (i : ℕ) : (level α p i).comap b = ambient α p i := by
    ext x
    change (h i).symm (QuotientGroup.mk' _ x) = 1 ↔ _
    rw [← map_one (h i).symm,(h i).symm.injective.eq_iff]
    exact QuotientGroup.eq_one_iff _
  refine ⟨b,?_,MonoidHom.ext fun g => Subtype.ext (funext fun i => ht i g),hk⟩
  apply (MonoidHom.ker_eq_bot_iff b).mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have ha : x ∈ ⨅ i, ambient α p i := by
    apply Subgroup.mem_iInf.mpr
    intro i
    rw [← hk,Subgroup.mem_comap,MonoidHom.mem_ker.mp hx]
    exact Subgroup.one_mem _
  rw [show (⨅ i, ambient α p i) = ⊥ from (residual α p hp).iInf_pSeries hp,
    Subgroup.mem_bot] at ha
  exact ha

theorem local_proposition [Group.FG G] [Nontrivial G] {e : G →* P α}
    (he : Function.Injective e) (hp : p.Prime) :
    ∃ b : P α →* Free α p, Function.Injective b ∧ b.comp (unit _) = incl α p ∧
      let H := fun i => (level α p i).comap (b.comp e)
      IsRFRSChain H ∧ (∀ i, ∃ a : ℕ, (H i).index = p^a) ∧ ∃ i, ∀ n ≥ i,
        ∃ χ : H n →* Multiplicative ℤ, Function.Surjective χ ∧ IsFreeGroup χ.ker := by
  obtain ⟨b,hi,hb,h⟩ := realization α hp
  refine ⟨b,hi,hb,?_⟩
  have heq : (fun i => (level α p i).comap (b.comp e)) = stage e p :=
    funext fun i => congrArg (fun U : Subgroup (P α) => U.comap e) (h i)
  let good (H : ℕ → Subgroup G) : Prop :=
    IsRFRSChain H ∧ (∀ i, ∃ a : ℕ, (H i).index = p^a) ∧ ∃ i, ∀ n ≥ i,
      ∃ χ : H n →* Multiplicative ℤ, Function.Surjective χ ∧ IsFreeGroup χ.ker
  exact Eq.mpr (congrArg good heq) ⟨chain hp he,index hp e,local_stage he hp⟩

end Parafree.Pro.Homology.ProP

end

/-!
## Identifying each next level with the continuous Frattini subgroup
-/

noncomputable section

namespace Parafree.Pro.Homology.ProP

universe u

open Frattini

variable {α : Type u} {p i : ℕ}

def charContinuous (f : level α p i →* Cp p) : Prop :=
  ∃ n, (level α p n).comap (level α p i).subtype ≤ f.ker

theorem level_zero (α : Type u) (p : ℕ) : level α p 0 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨g,hg⟩ := approx x 0
  rw [level,MonoidHom.mem_ker,hg 0 le_rfl]
  exact (mem_level _ _).mpr (Subgroup.mem_top g)

theorem level_antitone (α : Type u) (p : ℕ) : Antitone (level α p) := by
  intro i j h x hx
  change x.val i = 1
  rw [← x.property _ _ h,show x.val j = 1 from hx,map_one]

theorem extendLevel (f : src α p i →* Cp p) :
    ∃ t : level α p i →* Cp p, (level α p (i+1)).comap (level α p i).subtype ≤ t.ker ∧
      ∀ g : src α p i, t ⟨incl α p g.val,(mem_level _ _).mpr g.property⟩ = f g := by
  let a := (QuotientGroup.mk' (src α p (i+1))).comp (src α p i).subtype
  let b := (coord α p (i+1)).comp (level α p i).subtype
  have ha : a.ker ≤ f.ker := by
    intro g hg
    have hu : g.val ∈ src α p (i+1) := (QuotientGroup.eq_one_iff _).mp hg
    exact (mem_pStep.mp hu).choose_spec f
  have hb (x : level α p i) : ∃ g, a g = b x := by
    obtain ⟨g,hg⟩ := approx x.val (i+1)
    have h : incl α p g ∈ level α p i := (hg i (Nat.le_succ i)).symm.trans x.property
    exact ⟨⟨g,(mem_level _ _).mp h⟩,(hg _ le_rfl).symm⟩
  obtain ⟨t,ht,he⟩ := through a f b ha hb
  exact ⟨t,ht,fun g => he _ g rfl⟩

theorem next_level (x : level α p i) :
    x.val ∈ level α p (i+1) ↔ ∀ f : level α p i →* Cp p, charContinuous f → f x = 1 := by
  constructor
  · rintro hx f ⟨n,hn⟩
    obtain ⟨g,hg⟩ := approx x.val (max (i+1) n)
    have hu : incl α p g ∈ level α p (i+1) :=
      (hg _ (le_max_left _ _)).symm.trans hx
    have hv := (mem_level _ _).mp hu
    have hw : incl α p g ∈ pStep p (level α p i) :=
      pStep_functorial (H := src α p i) (U := level α p i) (incl α p)
        (fun u h => (mem_level i u).mpr h) hv
    obtain ⟨hy,ht⟩ := mem_pStep.mp hw
    exact (eq_on_fibers (a := (coord α p n).comp (level α p i).subtype)
      (b := f) hn (x := x) (y := ⟨incl α p g,hy⟩) (hg _ (le_max_right _ _))).trans (ht f)
  intro h
  obtain ⟨g,hg⟩ := approx x.val (i+1)
  have hy : incl α p g ∈ level α p i := (hg i (Nat.le_succ i)).symm.trans x.property
  have hu := (mem_level _ _).mp hy
  have hw : g ∈ src α p (i+1) := by
    refine mem_pStep.mpr ⟨hu,fun f => ?_⟩
    obtain ⟨t,ht,he⟩ := extendLevel f
    have heq : t x = t ⟨incl α p g,hy⟩ :=
      eq_on_fibers (a := (coord α p (i+1)).comp (level α p i).subtype)
        (b := t) ht (x := x) (y := ⟨incl α p g,hy⟩) (hg _ le_rfl)
    exact (he ⟨g,hu⟩).symm.trans (heq.symm.trans (h t ⟨i+1,ht⟩))
  exact (hg _ le_rfl).trans ((mem_level _ _).mpr hw)

end Parafree.Pro.Homology.ProP

end

/-!
## The closed subgroup generated by commutators and p-th powers
-/

noncomputable section

namespace Parafree.Pro.Homology.ProP

universe u

open Frattini

variable {α G : Type u} [Group G] {p i : ℕ}

theorem powers (hp : p.Prime) (x : G) :
    (∀ f : G →* Cp p, f x = 1) ↔ ∃ y : G, x * (y ^ p)⁻¹ ∈ commutator G := by
  let _ : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    have hz : modAb p x = 0 := by
      by_contra hn
      have hm : modAb p x ∉ (⊥ : Submodule (ZMod p) (ModAb G p)) := hn
      obtain ⟨φ,hφ,_⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hm inferInstance
      obtain ⟨f,rfl⟩ := (modAbEquiv G p (ZMod p)).surjective φ
      apply hφ
      change modAbLift p f (modAb p x) = 0
      rw [modAbLift_apply,h f,toAdd_one]
    obtain ⟨a,ha⟩ := (modAb_eq_zero x).mp hz
    obtain ⟨y,rfl⟩ := ab_surjective a
    refine ⟨y,(ab_eq_zero_iff _).mp ?_⟩
    rw [ab_mul,ab_inv,ab_pow,ha,add_neg_cancel]
  rintro ⟨y,hy⟩
  rw [← ab_eq_zero_iff,ab_mul,ab_inv,ab_pow,← sub_eq_add_neg,sub_eq_zero] at hy
  exact mem_evaluateAll_ker.mp (mem_evaluateAll_ker_of_dvd ⟨ab y,hy⟩)

/-- Membership in the closure, stated in the inverse limit topology. -/
theorem closed_powers (hp : p.Prime) (x : level α p i) :
    x.val ∈ level α p (i+1) ↔ ∀ n, ∃ y z : level α p i, z ∈ commutator (level α p i) ∧
      coord α p n x.val = coord α p n (z * y ^ p).val := by
  constructor
  · intro hx n
    obtain ⟨g,hg⟩ := approx x.val (max (i+1) n)
    have hu : incl α p g ∈ level α p (i+1) :=
      (hg _ (le_max_left _ _)).symm.trans hx
    have hv := (mem_level _ _).mp hu
    have hw : incl α p g ∈ pStep p (level α p i) :=
      pStep_functorial (H := src α p i) (U := level α p i) (incl α p)
        (fun u h => (mem_level i u).mpr h) hv
    obtain ⟨hy,ht⟩ := mem_pStep.mp hw
    let a : level α p i := ⟨incl α p g,hy⟩
    obtain ⟨y,hy'⟩ := (powers hp a).mp ht
    refine ⟨y,a * (y ^ p)⁻¹,hy',?_⟩
    rw [inv_mul_cancel_right]
    exact hg _ (le_max_right _ _)
  intro h
  apply (next_level x).mpr
  rintro f ⟨n,hn⟩
  obtain ⟨y,z,hz,he⟩ := h n
  have heq : f x = f (z*y^p) :=
    eq_on_fibers (a := (coord α p n).comp (level α p i).subtype)
      (b := f) hn (x := x) (y := z*y^p) he
  exact heq.trans ((powers hp (z*y^p)).mpr ⟨y,by rw [mul_inv_cancel_right];exact hz⟩ f)

end Parafree.Pro.Homology.ProP

end

/-!
## Each open level is the pro-p completion of a free group of finite rank
-/

noncomputable section

namespace Parafree.Pro.Homology.ProP

universe u v

open Frattini

variable {α : Type u} {p i : ℕ} {R : Type v} [Group R]

def dense (α : Type u) (p i : ℕ) : src α p i →* level α p i :=
  ((incl α p).comp (src α p i).subtype).codRestrict (level α p i)
    fun g => (mem_level _ _).mpr g.property

def atLevel (α : Type u) (p i n : ℕ) : level α p i →* Term α p n :=
  (coord α p n).comp (level α p i).subtype

theorem level_approx (x : level α p i) (n : ℕ) :
    ∃ g : src α p i, ∀ j ≤ n, atLevel α p i j (dense α p i g) = atLevel α p i j x := by
  obtain ⟨g,hg⟩ := approx x.val (max n i)
  have hi : incl α p g ∈ level α p i := (hg _ (le_max_right _ _)).symm.trans x.property
  exact ⟨⟨g,(mem_level _ _).mp hi⟩,fun j hj => (hg j (hj.trans (le_max_left _ _))).symm⟩

theorem level_free [Finite α] (hp : p.Prime) (i : ℕ) :
    Group.FG (src α p i) ∧ IsFreeGroup (src α p i) := by
  obtain ⟨b,hb⟩ := pfinite (G := FreeGroup α) hp i
  let _ : (src α p i).FiniteIndex := Subgroup.finiteIndex_iff.mpr (hb ▸ pow_ne_zero b hp.ne_zero)
  exact ⟨inferInstance,inferInstance⟩

theorem level_universal [Finite α] [Finite R] (hp : p.Prime)
    (hr : IsPGroup p R) (t : src α p i →* R) :
    ∃! k : level α p i →* R,
      (∃ n, (atLevel α p i n).ker ≤ k.ker) ∧ k.comp (dense α p i) = t := by
  obtain ⟨hf,hu⟩ := term_finite (α := α) hp i
  let U := src α p i
  obtain ⟨B,hB,fB,hb,b,he⟩ := wreath_refine hp hu hr (QuotientGroup.mk' U)
    U (QuotientGroup.ker_mk' U).le t
  obtain ⟨n,hn⟩ := pSeries_le_ker hp hb b
  let a := (atLevel α p i n).comp (dense α p i)
  have ha : a.ker ≤ t.ker := by
    intro g hg
    exact he (hn (show g.val ∈ src α p n from (QuotientGroup.eq_one_iff _).mp hg))
  obtain ⟨k,hk,hk'⟩ := through a t (atLevel α p i n) ha fun x => by
    obtain ⟨g,hg⟩ := level_approx x n
    exact ⟨g,hg n le_rfl⟩
  refine ⟨k,⟨⟨n,hk⟩,MonoidHom.ext fun g => hk' _ g rfl⟩,?_⟩
  rintro f ⟨⟨m,hm⟩,he'⟩
  apply MonoidHom.ext
  intro x
  obtain ⟨g,hg⟩ := level_approx x (max m n)
  exact (eq_on_fibers hm (hg _ (le_max_left _ _))).symm.trans
    ((DFunLike.congr_fun he' g).trans (hk' x g (hg _ (le_max_right _ _))).symm)

end Parafree.Pro.Homology.ProP

end

/-!
## The two rational layers for every RFRS chain
-/

noncomputable section

namespace Parafree.Pro.Homology.Frattini

universe u

variable {G : Type u} [Group G] {H : ℕ → Subgroup G}

/-- The auxiliary sequence N, using H₁ with rational coefficients. -/
def N (H : ℕ → Subgroup G) : ℕ → Subgroup G
  | 0 => ⊤
  | i+1 => (rationalKernel (H i)).map (H i).subtype

theorem core_map (H : ℕ → Subgroup G) {i j : ℕ} (f : G →* G)
    (hf : H i ≤ (H j).comap f) : N H (i+1) ≤ (N H (j+1)).comap f := by
  rintro _ ⟨x,hx,rfl⟩
  let t : H i →* H j := (f.comp (H i).subtype).codRestrict _ (fun x => hf x.property)
  exact Subgroup.mem_map.mpr ⟨t x,rationalKernel_functorial t hx,rfl⟩

variable (h : IsRFRSChain H)

include h

theorem core_normal (i : ℕ) : (N H i).Normal := by
  cases i with
  | zero => rw [N];infer_instance
  | succ i =>
    constructor
    intro x hx g
    exact core_map H (i := i) (j := i) (MulAut.conj g).toMonoidHom
      (fun y hy => (h.normal i).conj_mem y hy g) hx

theorem core_desc : Antitone (N H) := by
  apply antitone_nat_of_succ_le
  intro i
  cases i with
  | zero => exact le_top
  | succ i => exact core_map H (MonoidHom.id _) (h.descending (Nat.le_succ i))

theorem core_le (i : ℕ) : N H i ≤ H i := by
  cases i with
  | zero => rw [h.start]; exact le_top
  | succ i => exact h.rational i

theorem core_free [Group.FG G] (i : ℕ) :
    ∃ r : ℕ, ∃ t : H i →* Multiplicative (Fin r → ℤ),
      Function.Surjective t ∧ t.ker.map (H i).subtype = N H (i+1) := by
  let _ := h.finiteIndex i
  obtain ⟨n,ι,hι,d,hd,⟨E⟩⟩ := ab_decomposition (G := H i)
  let _ : ∀ j, NeZero (d j) := fun j => ⟨hd j⟩
  exact ⟨n,freeProjection E,freeProjection_surjective E,by rw [freeProjection_ker,N]⟩

theorem two_layers [Group.FG G] (i : ℕ) :
    (N H i).Normal ∧ (N H (i+1)).Normal ∧ N H (i+1) ≤ N H i ∧ N H i ≤ H i ∧
    N H (i+1) ≤ H (i+1) ∧ H (i+1) ≤ H i ∧
    ∃ r : ℕ, Nonempty ((H i ⧸ rationalKernel (H i)) ≃* Multiplicative (Fin r → ℤ)) := by
  obtain ⟨r,t,hs,hk⟩ := core_free h i
  have he : t.ker = rationalKernel (H i) := by
    exact Subgroup.map_injective (H i).subtype_injective hk
  exact ⟨core_normal h _,core_normal h _,core_desc h (Nat.le_succ i),core_le h _,
    core_le h _,h.descending (Nat.le_succ i),r,
    ⟨(QuotientGroup.quotientMulEquivOfEq he.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ hs)⟩⟩

end Parafree.Pro.Homology.Frattini

end
