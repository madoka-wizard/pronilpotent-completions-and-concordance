module

public import Parafree.HmlCoboundary
public import Parafree.AbelianRank
public import Parafree.HmlCentralPiece
public import Parafree.CyclicIndex
public import Parafree.MagnusResidual
public import Mathlib.Tactic.Ring
public import Parafree.LimitCross
public import Parafree.FreeKernel
public import Parafree.AffineLimit
public import Parafree.KernelAction
public import Parafree.FiniteCross
public import Parafree.ConsequenceA
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## An integral splitting up to the order of the torsion subgroup
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Genus

open Surface Coeff groupHomology Finsupp

variable {G H : Type} [Group G] [Group H] {p r : ℕ}

/-- The decomposition includes the prime-to-p condition on the finite summand. -/
def Good (G : Type) [Group G] (p r : ℕ) : Prop :=
  ∃ (T : Type) (_ : AddCommGroup T) (_ : Finite T),
    ¬ p ∣ Nat.card T ∧ Nonempty (Ab G ≃+ (Fin r → ℤ) × T)

theorem good_primes (G : Type) [Group G] [Group.FG G] (m : ℕ) :
    ∃ p r : ℕ, m < p ∧ p.Prime ∧ Good G p r := by
  obtain ⟨r,ι,hι,d,hd,⟨E⟩⟩ := ab_decomposition (G := G)
  let _ : ∀ i, NeZero (d i) := fun i => ⟨hd i⟩
  let T := (i : ι) → ZMod (d i)
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (max m (Nat.card T) + 1)
  exact ⟨p,r,by omega,hpr,T,inferInstance,inferInstance,
    fun h => (Nat.not_le_of_lt (by omega : Nat.card T < p))
      (Nat.le_of_dvd Nat.card_pos h),⟨E⟩⟩

theorem scaled_split {X Y V T : Type}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup V] [AddCommGroup T]
    [Module.Projective ℤ Y] [Module.Projective ℤ V] [Finite T]
    (d : X →ₗ[ℤ] Y) (q : Y →ₗ[ℤ] V × T) (hq : Function.Surjective q)
    (he : ∀ y, q y = 0 ↔ y ∈ d.range) :
    ∃ t : Y →ₗ[ℤ] X, ∀ x, d (t (d x)) = Nat.card T • d x := by
  let f := (LinearMap.fst ℤ V T).comp q
  have hf : Function.Surjective f := fun v => by
    obtain ⟨y,hy⟩ := hq (v,0)
    exact ⟨y,congrArg Prod.fst hy⟩
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let a := Nat.card T • (LinearMap.id - s.comp f)
  have h (y : Y) : a y ∈ d.range := by
    apply (he _).mp
    change q (Nat.card T • (y - s (f y))) = 0
    rw [map_nsmul]
    apply Prod.ext
    · change Nat.card T • f (y - s (f y)) = 0
      rw [map_sub,← LinearMap.comp_apply,hs,LinearMap.id_apply,sub_self,smul_zero]
    · exact card_nsmul_eq_zero'
  obtain ⟨t,ht⟩ := Module.projective_lifting_property d.rangeRestrict
    (a.codRestrict d.range h) d.surjective_rangeRestrict
  refine ⟨t,fun x => ?_⟩
  have e : d (t (d x)) = a (d x) :=
    congrArg Subtype.val (LinearMap.congr_fun ht (d x))
  rw [e]
  change Nat.card T • (d x - s (q (d x)).1) = Nat.card T • d x
  rw [(he _).mpr ⟨x,rfl⟩,Prod.fst_zero,map_zero,sub_zero]

theorem Good.partial (h : Good G p r) :
    ∃ (n : ℕ) (t : (G →₀ ℤ) →ₗ[ℤ] (G × G →₀ ℤ)),
      (¬ p ∣ n) ∧ ∀ x, bd G (t (bd G x)) = n • bd G x := by
  obtain ⟨V,_,_,hp,⟨E⟩⟩ := h
  let A := Surface.trivial ℤ G
  let j := (cycles₁IsoOfIsTrivial A).inv
  let q := H1π A
  let f : (G →₀ ℤ) →ₗ[ℤ] H1 A := q.hom.comp j.hom
  let b : H1 A ≃+ Ab G :=
    (H1AddEquivOfIsTrivial _).trans (TensorProduct.rid ℤ (Ab G)).toAddEquiv
  let e : (H1 A) ≃ₗ[ℤ] (Fin r → ℤ) × V := (b.trans E).toIntLinearEquiv
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective q).mp inferInstance y
    obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective j).mp inferInstance z
    exact ⟨w,rfl⟩
  have hg (y) : (e.toLinearMap.comp f) y = 0 ↔ y ∈ (bd G).range := by
    change e (f y) = 0 ↔ _
    rw [map_eq_zero_iff _ e.injective]
    exact H1π_eq_zero_iff (j y)
  obtain ⟨t,ht⟩ := scaled_split (bd G) _ (e.surjective.comp hf) hg
  exact ⟨Nat.card V,t,hp,ht⟩

/-- The portion of the universal coefficient theorem needed in §7, proved on bar chains. -/
theorem Good.primitive [Fact p.Prime] [Subsingleton (second ℤ G)] (h : Good G p r)
    {c : G → G → ZMod p} (hc : Surface.Closed c) :
    ∃ f : G → ZMod p, ∀ x y, c x y = f y - f (x*y) + f x := by
  obtain ⟨n,t,hn,ht⟩ := h.partial
  have hn' : (n : ZMod p) ≠ 0 := fun he => hn ((ZMod.natCast_eq_zero_iff n p).mp he)
  let u := integrate ℤ c
  let a (x : G) := u (t (single x 1))
  refine ⟨fun x => (n : ZMod p)⁻¹ * a x, fun x y => ?_⟩
  have hz (v : G × G →₀ ℤ) : n • v - t (bd G v) ∈ cycles₂ (Surface.trivial ℤ G) := by
    change bd G (n • v - t (bd G v)) = 0
    rw [map_sub,map_nsmul,ht,sub_self]
  let w := single (x,y) (1 : ℤ)
  let z : cycles₂ (Surface.trivial ℤ G) := ⟨_,hz w⟩
  have hb : z.val ∈ boundaries₂ (Surface.trivial ℤ G) :=
    (pi₂_kernel z).mp (Subsingleton.elim _ _)
  have he : u (n • w - t (bd G w)) = 0 := kills_boundary ℤ hc hb
  have hw : bd G w = single y 1 - single (x*y) 1 + single x 1 :=
    d₂₁_single (A := Surface.trivial ℤ G) (x,y) 1
  rw [map_sub,sub_eq_zero,map_nsmul,nsmul_eq_mul,hw,map_add,map_sub,map_add,map_sub] at he
  unfold a
  rw [← mul_sub,← mul_add,← he,inv_mul_cancel_left₀ hn']
  simp only [u,w,integrate,linearCombination_single,one_smul]

end Parafree.Pro.Homology.Revised.Genus

end

/-!
## Free coordinates of the abelianization and prime-order central kernels
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Genus

open Retraction Surface

variable {G H : Type} [Group G] [Group H] {p r : ℕ}
variable {Q : Type} [Group Q] [Fact p.Prime]

theorem Good.characters (h : Good G p r) :
    ∃ x : Fin r → G, UniversalTuple x (Cp p) := by
  obtain ⟨T,_,_,hp,⟨E⟩⟩ := h
  let e : FreeAbelianGroup (Fin r) ≃+ (Fin r → ℤ) :=
    (FreeAbelianGroup.equivFinsupp _).trans Finsupp.addEquivFunOnFinite
  let a := (E.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)).comp e.toAddMonoidHom
  let b := e.symm.toAddMonoidHom.comp ((AddMonoidHom.fst _ _).comp E.toAddMonoidHom)
  have he (v) : b (a v) = v := by
    change e.symm (E (E.symm (e v,0))).1 = v
    rw [E.apply_symm_apply,e.symm_apply_apply]
  choose x hx using fun i => ab_surjective (a (FreeAbelianGroup.of i))
  refine ⟨x,?_,?_⟩
  · intro f g hfg
    let F := abHomEquiv G (ZMod p) f
    let D := abHomEquiv G (ZMod p) g
    have hc : F.comp a = D.comp a := by
      apply FreeAbelianGroup.lift.symm.injective
      funext i
      change F (a (FreeAbelianGroup.of i)) = D (a (FreeAbelianGroup.of i))
      rw [← hx]
      exact (abHomEquiv_apply f (x i)).trans ((congrArg Multiplicative.toAdd
        (congrFun hfg i)).trans (abHomEquiv_apply g (x i)).symm)
    have ht (φ : Ab G →+ ZMod p) (t : T) : φ (E.symm (0,t)) = 0 := by
      have hn : (Nat.card T : ZMod p) ≠ 0 :=
        fun h0 => hp ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      apply (mul_left_cancel₀ hn)
      rw [mul_zero]
      rw [← nsmul_eq_mul,← map_nsmul,← map_nsmul,Prod.smul_mk,smul_zero,
        card_nsmul_eq_zero']
      change φ (E.symm 0) = 0
      rw [map_zero,map_zero]
    apply (abHomEquiv G (ZMod p)).injective
    apply AddMonoidHom.ext
    intro z
    obtain ⟨⟨v,t⟩,rfl⟩ := E.symm.surjective z
    have hv : F (E.symm (v,0)) = D (E.symm (v,0)) := by
      have hv' : F (E.symm (e (e.symm v),0)) = D (E.symm (e (e.symm v),0)) :=
        DFunLike.congr_fun hc (e.symm v)
      rwa [e.apply_symm_apply] at hv'
    change F _ = D _
    rw [show (v,t) = (v,(0:T)) + (0,t) by simp,map_add,map_add,map_add,hv,ht,ht]
  intro y
  let f := (FreeAbelianGroup.lift (fun i => (y i).toAdd)).comp b
  refine ⟨(abHomEquiv G (ZMod p)).symm f,?_⟩
  funext i
  apply Multiplicative.toAdd.injective
  change ((abHomEquiv G (ZMod p)).symm f (x i)).toAdd = (y i).toAdd
  rw [abHomEquiv_symm_apply,hx]
  unfold f
  rw [AddMonoidHom.comp_apply,he,FreeAbelianGroup.lift_apply_of]

def primeChar {Z : Subgroup Q} (hz : Nat.card Z = p) : Z ≃* Cp p :=
  mulEquivOfPrimeCardEq hz (show Nat.card (Cp p) = p from
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p))

theorem prime_tuple {x : Fin r → G} (hx : UniversalTuple x (Cp p))
    {Z : Subgroup Q} (hz : Nat.card Z = p) : UniversalTuple x Z := by
  let e := primeChar hz
  constructor
  · intro f g h
    have he : e.toMonoidHom.comp f = e.toMonoidHom.comp g :=
      hx.1 (funext fun i => congrArg e (congrFun h i))
    exact MonoidHom.ext fun a => e.injective (DFunLike.congr_fun he a)
  intro v
  obtain ⟨f,hf⟩ := hx.2 (fun i => e (v i))
  exact ⟨e.symm.toMonoidHom.comp f,funext fun i => e.symm_apply_eq.mpr (congrFun hf i)⟩

theorem adjust {Z : Subgroup Q} (hc : Z ≤ Subgroup.center Q)
    (f : G →* Q) (t : G →* Z) :
    ∃ g : G →* Q, ∀ b : G, g b = (t b).val * f b := by
  refine ⟨MonoidHom.mk' (fun b => (t b).val * f b) ?_,fun _ => rfl⟩
  intro b d
  rw [map_mul,map_mul,Subgroup.coe_mul,mul_assoc (t b).val (f b),
    ← mul_assoc (f b) (t d).val,Subgroup.mem_center_iff.mp (hc (t d).property) (f b)]
  simp only [mul_assoc]

end Parafree.Pro.Homology.Revised.Genus

end

/-!
## Central lifts to finite p-groups for Theorem D
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Genus

open Retraction Surface

variable {G H : Type} [Group G] [Group H] {p r : ℕ}
variable {Q : Type} [Group Q] [Fact p.Prime] {Z : Subgroup Q}

theorem Good.lift [Subsingleton (second ℤ G)] (h : Good G p r)
    (hc : Z ≤ Subgroup.center Q) (hz : Nat.card Z = p) [Z.Normal]
    (f : G →* Q ⧸ Z) :
    ∃ F : G →* Q, (QuotientGroup.mk' Z).comp F = f := by
  let q := QuotientGroup.mk' Z
  choose s hs using fun x => QuotientGroup.mk'_surjective Z (f x)
  change ∀ x, q (s x) = f x at hs
  have hm (x y : G) : s x * s y * (s (x*y))⁻¹ ∈ Z := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q _ = 1
    rw [map_mul,map_inv,map_mul,hs,hs,hs,map_mul,mul_inv_cancel]
  let d (x y : G) : Z := ⟨_,hm x y⟩
  have hd (x y : G) : (d x y).val * s (x*y) = s x * s y := inv_mul_cancel_right _ _
  let e := primeChar hz
  let c (x y : G) := (e (d x y)).toAdd
  have he (x y z : G) : d x y * d (x*y) z = d y z * d x (y*z) := by
    apply Subtype.ext
    apply mul_right_cancel (b := s (x*y*z))
    rw [Subgroup.coe_mul,Subgroup.coe_mul,mul_assoc (d x y).val,hd,
      ← mul_assoc,hd,mul_assoc (d y z).val,mul_assoc x y z,hd,← mul_assoc (d y z).val,
      ← Subgroup.mem_center_iff.mp (hc (d y z).property) (s x),mul_assoc (s x) (d y z).val,hd,mul_assoc]
  have hc' : Surface.Closed c := by
    intro x y z
    have hh : c x y + c (x*y) z = c y z + c x (y*z) := by
      have hh := congrArg e (he x y z)
      rw [map_mul,map_mul] at hh
      exact congrArg Multiplicative.toAdd hh
    calc
      _ = (c y z + c x (y*z)) - (c x y + c (x*y) z) := by abel
      _ = 0 := by rw [hh,sub_self]
  obtain ⟨b,hb⟩ := h.primitive hc'
  let a (x : G) := e.symm (Multiplicative.ofAdd (b x))
  have ha (x y : G) : a x * a y = d x y * a (x*y) := by
    apply e.injective
    rw [map_mul,map_mul]
    apply Multiplicative.toAdd.injective
    simp only [a,e.apply_symm_apply]
    change b x + b y = c x y + b (x*y)
    rw [hb]
    abel
  let F : G →* Q := MonoidHom.mk' (fun x => (a x).val⁻¹ * s x) (by
    intro x y
    have hcent (v : Q) : v * (a y).val⁻¹ = (a y).val⁻¹ * v :=
      Subgroup.mem_center_iff.mp ((Subgroup.center Q).inv_mem (hc (a y).property)) v
    rw [mul_assoc (a x).val⁻¹ (s x),← mul_assoc (s x),hcent,
      mul_assoc (a y).val⁻¹,← mul_assoc,← hd]
    have hm' : (a x).val⁻¹ * (a y).val⁻¹ * (d x y).val = (a (x*y)).val⁻¹ := by
      rw [← mul_inv_rev,Subgroup.mem_center_iff.mp (hc (a x).property) (a y).val,
        ← Subgroup.coe_mul,ha,Subgroup.coe_mul,mul_inv_rev,inv_mul_cancel_right]
    rw [← mul_assoc,hm'])
  refine ⟨F,MonoidHom.ext fun x => ?_⟩
  change q ((a x).val⁻¹ * s x) = f x
  rw [map_mul,map_inv,show q (a x).val = 1 from (QuotientGroup.eq_one_iff _).mpr
    (a x).property,inv_one,one_mul,hs]

theorem Good.universal [Subsingleton (second ℤ G)] (h : Good G p r)
    {x : Fin r → G} (hx : UniversalTuple x (Cp p))
    [Finite Q] (hq : IsPGroup p Q) : UniversalTuple x Q := by
  induction e : Nat.card Q using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    rcases subsingleton_or_nontrivial Q with ht|ht
    · exact ⟨fun _ _ _ => MonoidHom.ext fun _ => Subsingleton.elim _ _,
        fun _ => ⟨1,funext fun _ => Subsingleton.elim _ _⟩⟩
    obtain ⟨Z,hc,hz⟩ := central_piece hq
    let _ := central_normal hc
    let q := QuotientGroup.mk' Z
    have hu := ih _ ((smaller hz).trans_eq e) (hq.to_quotient Z) rfl
    have hv := prime_tuple hx hz
    constructor
    · intro f g hfg
      have he : q.comp f = q.comp g := hu.1 (funext fun i => congrArg q (congrFun hfg i))
      have hd (a : G) : f a * (g a)⁻¹ ∈ Z := by
        apply (QuotientGroup.eq_one_iff _).mp
        change q _ = 1
        rw [map_mul,map_inv,show q (f a) = q (g a) from DFunLike.congr_fun he a,mul_inv_cancel]
      have hδ : delta hc f g hd = 1 := by
        apply hv.1
        funext i
        exact Subtype.ext (mul_inv_eq_one.mpr (congrFun hfg i))
      exact MonoidHom.ext fun a => mul_inv_eq_one.mp
        (congrArg Subtype.val (DFunLike.congr_fun hδ a))
    intro v
    obtain ⟨u,hu'⟩ := hu.2 (q ∘ v)
    obtain ⟨F,hF⟩ := h.lift hc hz u
    have hd (i : Fin r) : v i * (F (x i))⁻¹ ∈ Z := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q _ = 1
      have hh : q (F (x i)) = q (v i) :=
        (DFunLike.congr_fun hF (x i)).trans (congrFun hu' i)
      rw [map_mul,map_inv,hh,mul_inv_cancel]
    obtain ⟨t,ht⟩ := hv.2 (fun i => ⟨_,hd i⟩)
    obtain ⟨g,hg⟩ := adjust hc F t
    refine ⟨g,funext fun i => ?_⟩
    change g (x i) = v i
    rw [hg,show (t (x i)).val = v i * (F (x i))⁻¹ from
      congrArg Subtype.val (congrFun ht i),inv_mul_cancel_right]

theorem Good.counts [Subsingleton (second ℤ G)] (h : Good G p r) :
    CountsPLifts.{0,0} G p r := by
  obtain ⟨x,hx⟩ := h.characters
  intro D B _ _ _ _ hD hB π hπ f
  exact (h.universal hx hD).card_lifts (h.universal hx hB) π hπ f

end Parafree.Pro.Homology.Revised.Genus

end

/-!
## Transfer of all finite p-group tests by unmarked nilpotent quotients
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Genus

open Surface

variable {G H : Type} [Group G] [Group H] {p r : ℕ}
variable {Q : Type} [Group Q] {n : ℕ}

def Same (G H : Type) [Group G] [Group H] : Prop :=
  ∀ n : ℕ, Nonempty ((G ⧸ lowerCentral G n) ≃* (H ⧸ lowerCentral H n))

theorem Same.symm (h : Same G H) : Same H G :=
  fun i => (h i).map MulEquiv.symm

theorem on_quotient {x : Fin r → G} (h : UniversalTuple x Q)
    (hq : lowerCentral Q n = ⊥)
    (e : (G ⧸ lowerCentral G n) ≃* (H ⧸ lowerCentral H n))
    {y : Fin r → H} (hy : ∀ i, QuotientGroup.mk' (lowerCentral H n) (y i) =
      e (QuotientGroup.mk' (lowerCentral G n) (x i))) : UniversalTuple y Q := by
  let a := QuotientGroup.mk' (lowerCentral G n)
  let b := QuotientGroup.mk' (lowerCentral H n)
  let w (f : H →* Q) := QuotientGroup.lift (lowerCentral H n) f (lowerCentral_le_ker f hq)
  let L (f : H →* Q) := (w f).comp (e.toMonoidHom.comp a)
  have he (f : H →* Q) (i : Fin r) : L f (x i) = f (y i) := by
    change w f (e (a (x i))) = _
    rw [← show b (y i) = e (a (x i)) from hy i]
    rfl
  constructor
  · intro f g hfg
    have hl : L f = L g := by
      apply h.1
      funext i
      exact (he _ i).trans ((congrFun hfg i).trans (he _ i).symm)
    apply MonoidHom.ext
    intro z
    obtain ⟨v,hv⟩ := e.surjective (b z)
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral G n) v
    have hv' : e (a u) = b z := hv
    have hw : w f (e (a u)) = w g (e (a u)) := DFunLike.congr_fun hl _
    rw [hv'] at hw
    exact hw
  intro t
  obtain ⟨f,hf⟩ := h.2 t
  let k := QuotientGroup.lift (lowerCentral G n) f (lowerCentral_le_ker f hq)
  refine ⟨k.comp (e.symm.toMonoidHom.comp b),funext fun i => ?_⟩
  change k (e.symm (b (y i))) = t i
  rw [show b (y i) = e (a (x i)) from hy i,e.symm_apply_apply]
  exact congrFun hf i

/-- An alternative to the lower p-central series argument of §7, counting each prescribed fibre.
The quotient isomorphism may depend on the pair of finite groups. -/
theorem Same.lifts [Subsingleton (second ℤ G)] (h : Same G H)
    (hp : p.Prime) (hg : Good G p r) : CountsPLifts.{0,0} H p r := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := hg.characters
  intro D B _ _ _ _ hD hB π hπ f
  obtain ⟨a,ha⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hD.isNilpotent
  obtain ⟨b,hb⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hB.isNilpotent
  let n := max a b
  obtain ⟨e⟩ := h n
  choose y hy using fun i => QuotientGroup.mk'_surjective (lowerCentral H n)
    (e (QuotientGroup.mk' (lowerCentral G n) (x i)))
  have hu : UniversalTuple y D := on_quotient (hg.universal hx hD) (le_bot_iff.mp
    ((Subgroup.lowerCentralSeries_antitone ⊤ (le_max_left a b)).trans ha.le)) e hy
  have hv : UniversalTuple y B := on_quotient (hg.universal hx hB) (le_bot_iff.mp
    ((Subgroup.lowerCentralSeries_antitone ⊤ (le_max_right a b)).trans hb.le)) e hy
  exact hu.card_lifts hv π hπ f

theorem Same.large_primes [Group.FG G] [Subsingleton (second ℤ G)] (h : Same G H)
    (m : ℕ) : ∃ p r : ℕ, m < p ∧ p.Prime ∧ CountsPLifts.{0,0} H p r := by
  obtain ⟨p,r,hm,hp,hg⟩ := good_primes G m
  exact ⟨p,r,hm,hp,h.lifts hp hg⟩

theorem rank_pos [Nontrivial G] (h : CountsPLifts.{0,0} G p r)
    (hr : ResiduallyP G p) : 0 < r := by
  obtain ⟨x,hx⟩ := exists_ne (1 : G)
  obtain ⟨Q,hQ,hf,hq,f,he⟩ := hr x hx
  by_contra! hle
  have hc : Nat.card (G →* Q) = 1 := by rw [h.card_hom Q hq,Nat.eq_zero_of_le_zero hle,pow_zero]
  have hs : Subsingleton (G →* Q) := (Nat.card_eq_one_iff_unique.mp hc).1
  exact he (DFunLike.congr_fun (hs.elim f 1) x)

end Parafree.Pro.Homology.Revised.Genus

end

/-!
## Commuting pairs and integral characters via finite Heisenberg groups
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Genus

variable {G H : Type} [Group G] [Group H] {p r : ℕ}

@[ext] structure Heis (m : ℕ) where
  a : ZMod m
  b : ZMod m
  c : ZMod m

namespace Heis

variable {m : ℕ}

instance : Mul (Heis m) := ⟨fun x y => ⟨x.a + y.a,x.b + y.b,x.c + y.c + x.a*y.b⟩⟩
instance : One (Heis m) := ⟨⟨0,0,0⟩⟩
instance : Inv (Heis m) := ⟨fun x => ⟨-x.a,-x.b,-x.c + x.a*x.b⟩⟩

theorem val_mul (x y : Heis m) : x*y = ⟨x.a + y.a,x.b + y.b,x.c + y.c + x.a*y.b⟩ := rfl
theorem val_one : (1 : Heis m) = ⟨0,0,0⟩ := rfl
theorem val_inv (x : Heis m) : x⁻¹ = ⟨-x.a,-x.b,-x.c+x.a*x.b⟩ := rfl

instance : Group (Heis m) where
  mul_assoc x y z := by apply Heis.ext <;> simp only [val_mul] <;> ring
  one_mul x := by apply Heis.ext <;> simp only [val_mul,val_one] <;> ring
  mul_one x := by apply Heis.ext <;> simp only [val_mul,val_one] <;> ring
  inv_mul_cancel x := by apply Heis.ext <;> simp only [val_mul,val_one,val_inv] <;> ring

def coordinates (m : ℕ) : Heis m ≃ ZMod m × ZMod m × ZMod m :=
  ⟨fun x => (x.a,x.b,x.c),fun y => ⟨y.1,y.2.1,y.2.2⟩,fun _ => rfl,fun _ => rfl⟩

instance [NeZero m] : Finite (Heis m) := Finite.of_equiv _ (coordinates m).symm

def projection (m : ℕ) : Heis m →* Cp m × Cp m where
  toFun x := (Multiplicative.ofAdd x.a,Multiplicative.ofAdd x.b)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem onto (m : ℕ) : Function.Surjective (projection m) :=
  fun y => ⟨⟨y.1.toAdd,y.2.toAdd,0⟩,rfl⟩

theorem primeGroup (p k : ℕ) [NeZero (p^k)] : IsPGroup p (Heis (p^k)) := by
  apply IsPGroup.of_card (n := k+(k+k))
  rw [Nat.card_congr (coordinates _),Nat.card_prod,Nat.card_prod,Nat.card_zmod,
    pow_add,pow_add]

theorem determinant {x y : Heis m} (h : Commute x y) : x.a*y.b = y.a*x.b := by
  have hc : x.c + y.c + x.a*y.b = y.c + x.c + y.a*x.b := congrArg Heis.c h.eq
  rw [add_comm y.c x.c] at hc
  exact add_left_cancel hc

end Heis

theorem dependent {x y : G} (hxy : Commute x y) (c : CountsPLifts.{0,0} G p r)
    (hp : p.Prime) (a b : G →* Multiplicative ℤ) :
    (a x).toAdd * (b y).toAdd = (a y).toAdd * (b x).toAdd := by
  apply sub_eq_zero.mp
  apply int_zero_of_prime_power_cast hp
  intro k
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let m := p ^ k
  have hP : IsPGroup p (Cp m × Cp m) := by
    apply IsPGroup.of_card (n := k+k)
    rw [Nat.card_prod,Nat.card_congr (Multiplicative.toAdd (α := ZMod m)),
      Nat.card_zmod,pow_add]
  let t := (cyclicReduction a m).prod (cyclicReduction b m)
  obtain ⟨u,hu⟩ := c.exists_lift (Heis.primeGroup p k) hP
    (Heis.projection m) (Heis.onto m) t
  have ha (v : G) : (u v).a = ((a v).toAdd : ZMod m) :=
    congrArg (fun z : Cp m × Cp m => z.1.toAdd) (DFunLike.congr_fun hu v)
  have hb (v : G) : (u v).b = ((b v).toAdd : ZMod m) :=
    congrArg (fun z : Cp m × Cp m => z.2.toAdd) (DFunLike.congr_fun hu v)
  have hh := Heis.determinant (hxy.map u)
  rw [ha,ha,hb,hb] at hh
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,sub_eq_zero]
  exact hh

end Parafree.Pro.Homology.Revised.Genus

end

/-!
## The rational tower and separating crossed maps at one prime
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Genus

open Fractions

variable {G H : Type} [Group G] [Group H] {p r : ℕ}

/-- Finite lifting and separation at one prime, together with a positive rank. -/
structure Data (G : Type) [Group G] (p r : ℕ) : Prop where
  prime : p.Prime
  lifts : CountsPLifts.{0,0} G p r
  residual : ResiduallyP G p
  pos : 0 < r

namespace Data

variable [Group.FG G] (h : Data G p r)
include h

theorem series_index (i : ℕ) : ∃ a : ℕ, (pSeries G p i).index = p ^ a := by
  induction i with
  | zero => exact ⟨0, by simp [pSeries]⟩
  | succ i ih =>
    obtain ⟨a, ha⟩ := ih
    let H := pSeries G p i
    let _ : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a h.prime.ne_zero)
    have hc := (h.lifts.normal h.prime h.pos H ha).ker_index h.prime
    refine ⟨1 + H.index * (r - 1) + a, ?_⟩
    change ((evaluateAll H p).ker.map H.subtype).index = _
    rw [Subgroup.index_map_subtype, hc, pow_add p _ a]
    exact congrArg (p ^ (1 + H.index * (r - 1)) * ·) ha

theorem series_finiteIndex (i : ℕ) : (pSeries G p i).FiniteIndex := by
  obtain ⟨a, ha⟩ := h.series_index i
  exact Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a h.prime.ne_zero)

theorem series_lifts (i : ℕ) :
    CountsPLifts.{0,0} (pSeries G p i) p (1 + (pSeries G p i).index * (r - 1)) := by
  obtain ⟨_, ha⟩ := h.series_index i
  exact h.lifts.normal h.prime h.pos _ ha

theorem rational (i : ℕ) :
    (rationalKernel (pSeries G p i)).map (pSeries G p i).subtype ≤ pSeries G p (i+1) := by
  let _ := h.series_finiteIndex i
  exact Subgroup.map_mono ((h.series_lifts i).rationalKernel_le h.prime)

theorem rational_quotient (i : ℕ) :
    Nonempty (((pSeries G p i) ⧸ rationalKernel (pSeries G p i)) ≃*
      Multiplicative (Fin (bettiOne (pSeries G p i)) → ℤ)) := by
  let _ := h.series_finiteIndex i
  rw [(h.series_lifts i).bettiOne_eq h.prime]
  exact (h.series_lifts i).rationalQuotient h.prime

/-- This is the rational tower from RationalTower with only a single-prime input. -/
theorem tower :
    ∃ T : Tower G, T.H = pSeries G p ∧ T.N = coreAt G p := by
  classical
  let U := pSeries G p
  let d (i : ℕ) := bettiOne (U i)
  let e (i : ℕ) := Classical.choice (h.rational_quotient i)
  let c (i : ℕ) (g : U i) := (e i (QuotientGroup.mk' (rationalKernel (U i)) g)).toAdd
  let w (i : ℕ) (x : G) (n : ℕ) :=
    if h : x ∈ U i then if hn : n < d i then c i ⟨x,h⟩ ⟨n,hn⟩ else 0 else 0
  have he (i : ℕ) : coreAt G p i ≤ U i := by
    cases i with
    | zero => exact le_rfl
    | succ j => exact h.rational j
  refine ⟨⟨U,coreAt G p,fun i => inferInstance,fun i => inferInstance,
    h.series_finiteIndex,rfl,pSeries_antitone G p,coreAt_antitone p,
    he,?_,w,?_,?_⟩,rfl,rfl⟩
  · intro x hx
    by_contra! hmem
    have hh := Subgroup.mem_iInf.mpr fun i => he i (hmem i)
    rw [show (⨅ i, U i) = ⊥ from h.residual.iInf_pSeries h.prime,Subgroup.mem_bot] at hh
    exact hx hh
  · intro i x hx y hy
    have hm : c i ⟨x*y,(U i).mul_mem hx hy⟩ = c i ⟨x,hx⟩ + c i ⟨y,hy⟩ := by
      change c i ((⟨x,hx⟩ : U i) * ⟨y,hy⟩) = _
      unfold c
      rw [map_mul,map_mul]
      rfl
    funext n
    by_cases hn : n < d i
    · simp [w,hx,hy,(U i).mul_mem hx hy,hn,hm]
    simp [w,hx,hy,(U i).mul_mem hx hy,hn]
  · intro i x hx
    have hc : w i x = 0 ↔ c i ⟨x,hx⟩ = 0 := by
      constructor
      · intro hz
        funext n
        simpa [w,hx,show n.val < d i from n.isLt] using congrFun hz n.val
      intro hz
      funext n
      simp [w,hx,hz]
    rw [hc,mem_coreAt hx]
    change e i (QuotientGroup.mk' (rationalKernel (U i)) ⟨x,hx⟩) = 1 ↔ _
    rw [map_eq_one_iff _ (e i).injective]
    exact QuotientGroup.eq_one_iff _

omit [Group.FG G] in
theorem pair {x y : G} (hn : ¬ Commute x y) :
    ∃ (B : Subgroup G) (hx : x ∈ B) (hy : y ∈ B),
      B.FiniteIndex ∧ Lifts B p ∧ (∃ i, pSeries G p i ≤ B) ∧
      Distinguishes p (⟨x,hx⟩ : B) ⟨y,hy⟩ ∧ Distinguishes p (⟨y,hy⟩ : B) ⟨x,hx⟩ := by
  have hp := h.prime
  have hne : x*y*(y*x)⁻¹ ≠ 1 := fun e => hn (mul_inv_eq_one.mp e)
  obtain ⟨Q,hQ,hf,hq,f,he⟩ := h.residual _ hne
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
  obtain ⟨i,hi⟩ := pSeries_le_ker hp hq f
  exact ⟨B,hx,hy,Subgroup.finiteIndex_of_le (MonoidHom.ker_le_comap f C),
    open_lifts hp hq h.pos h.lifts f C,
    ⟨i,hi.trans (MonoidHom.ker_le_comap _ _)⟩,⟨χ.comp q,hχ,hχ'⟩,⟨ψ.comp q,hψ,hψ'⟩⟩

open Filter

theorem detects (T : Tower G) (hp : p.Prime)
    (ht : T.H = pSeries G p)
    (L : T.stages hp) {x y : G} (hn : ¬ Commute x y) :
    Detects (T.limitModel hp L).act x y := by
  obtain ⟨B,hx,hy,hB,hl,⟨j,hj⟩,h₁,h₂⟩ := h.pair hn
  rw [T.limit_act]
  apply L.detects
  have hf (i) : IsPGroup p (G ⧸ T.H i) := by
    have hu : ∃ a : ℕ, (T.H i).index = p ^ a := by rw [ht];exact h.series_index i
    obtain ⟨a,ha⟩ := hu
    exact IsPGroup.of_card ((T.H i).index_eq_card.symm.trans ha)
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop j)] with i hi
  refine (T.model hp i).detects_image hp (T.indicable i) (T.virtAb i)
    (T.residual hp hf i) hl h₁ h₂ _ (QuotientGroup.mk'_surjective _) ?_
  rw [QuotientGroup.ker_mk']
  rw [← ht] at hj
  exact (T.le i).trans ((T.desc hi).trans hj)

end Data

end Parafree.Pro.Homology.Revised.Genus

end

/-!
## Cyclic centralizers at one prime, including for non-finitely-generated abelian subgroups
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Genus

open Fractions

variable {G H : Type} [Group G] [Group H] {p r : ℕ}

/-- Restrict an integral coordinate from the first layer seen by the subgroup. -/
theorem coordinate (T : Tower G) (A : Subgroup G) (ha : A ≠ ⊥) :
    ∃ (i : ℕ) (u : A ≤ T.H i) (f : T.H i →* Multiplicative ℤ),
      ∃ x : A, f (Subgroup.inclusion u x) ≠ 1 := by
  classical
  have hs : ∃ k, ¬ A ≤ T.N k := by
    by_contra! h
    apply ha
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    by_contra hn
    obtain ⟨i,hi⟩ := T.sep x hn
    exact hi (h i hx)
  let k := Nat.find hs
  have hk : ¬ A ≤ T.N k := Nat.find_spec hs
  have hk0 : k ≠ 0 := fun e => hk (by rw [e,T.start];exact le_top)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have u : A ≤ T.H i :=
    le_trans (not_not.mp (Nat.find_min hs (show i < k by omega))) (T.le _)
  rw [hi] at hk
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hk
  have hne : T.deg i x ≠ 0 := fun h => hx' ((T.ker _ _ (u hx)).mp h)
  obtain ⟨n,hn⟩ := Function.ne_iff.mp hne
  let f : T.H i →* Multiplicative ℤ :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (T.deg i g.val n)) (by
      intro g h
      change Multiplicative.ofAdd (T.deg i (g.val*h.val) n) = _
      rw [T.product i _ g.property _ h.property,Pi.add_apply]
      rfl)
  exact ⟨i,u,f,⟨x,hx⟩,fun h => hn (congrArg Multiplicative.toAdd h)⟩

theorem point_coordinate (T : Tower G) {x : G} (hx : x ≠ 1) :
    ∃ (i : ℕ) (u : x ∈ T.H i) (f : T.H i →* Multiplicative ℤ), f ⟨x,u⟩ ≠ 1 := by
  have h : Subgroup.zpowers x ≠ ⊥ := fun he => hx ((Subgroup.mem_bot).mp
    (he ▸ Subgroup.mem_zpowers x))
  obtain ⟨i,u,f,a,ha⟩ := coordinate T _ h
  let b : Subgroup.zpowers x := ⟨x,Subgroup.mem_zpowers x⟩
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp a.property
  have he : b ^ n = a := Subtype.ext hn
  refine ⟨i,u b.property,f,fun hf => ha ?_⟩
  have hu : f (Subgroup.inclusion u b) = 1 := hf
  rw [← he,map_zpow,map_zpow,hu,one_zpow]

theorem power_nonzero {x : G} {n : ℕ} (f : G →* Multiplicative ℤ)
    (hx : f x ≠ 1) (hn : 0 < n) : f (x^n) ≠ 1 := by
  intro he
  rw [map_pow] at he
  have ha := congrArg Multiplicative.toAdd he
  rw [toAdd_pow,toAdd_one,nsmul_eq_mul] at ha
  exact hx (Multiplicative.toAdd.injective
    ((mul_eq_zero.mp ha).resolve_left (Int.natCast_ne_zero.mpr hn.ne')))

namespace Data

variable [Group.FG G] (d : Data G p r)
include d

theorem torsionFree : NoFiniteSubgroups G := by
  intro A hA
  obtain ⟨T,_,_⟩ := d.tower
  by_contra h
  obtain ⟨_,u,f,x,hx⟩ := coordinate T _ h
  let q := f.comp (Subgroup.inclusion u)
  exact power_nonzero q (x := x) hx (orderOf_pos x) (by rw [pow_orderOf_eq_one,map_one])

theorem central_test (T : Tower G) (ht : T.H = pSeries G p)
    {i : ℕ} (f : T.H i →* Multiplicative ℤ) {x y : T.H i}
    (hc : Commute x y) (hx : f x ≠ 1) (hy : f y = 1) : y = 1 := by
  by_contra hne
  obtain ⟨j,hj,b,hb⟩ := point_coordinate T
    (show y.val ≠ 1 from fun he => hne (Subtype.ext he))
  let k := max i j
  let V := T.H k
  let a := f.comp (Subgroup.inclusion (T.desc (le_max_left i j)))
  let z := b.comp (Subgroup.inclusion (T.desc (le_max_right i j)))
  have hy' : y.val ∈ V := by
    rcases le_total i j with hu|hu
    · simpa only [V,k,max_eq_right hu] using hj
    simpa only [V,k,max_eq_left hu] using y.property
  let w : V := ⟨_,hy'⟩
  obtain ⟨n,hn,_,hv⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.finiteIndex_iff.mp (T.index k)) x.val
  let v : V := ⟨_,hv⟩
  have hc' : Commute v w := Subtype.ext (congrArg (fun z : T.H i => z.val) (hc.pow_left n).eq)
  have hl : CountsPLifts.{0,0} V p (1 + V.index * (r-1)) := by
    unfold V
    rw [ht]
    exact d.series_lifts k
  have hdet := dependent hc' hl d.prime a z
  have ha : a v ≠ 1 := power_nonzero f hx hn
  have hw : a w = 1 := hy
  rw [hw,toAdd_one,zero_mul] at hdet
  exact hb (Multiplicative.toAdd.injective ((mul_eq_zero.mp hdet).resolve_left
    (fun h => ha (Multiplicative.toAdd.injective h))))

theorem centralizers : CyclicCentralizers G := by
  obtain ⟨T,ht,_⟩ := d.tower
  intro g hg
  let A := Subgroup.centralizer ({g} : Set G)
  have ha : g ∈ A := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hn : A ≠ ⊥ := fun e => hg (Subgroup.mem_bot.mp (e ▸ ha))
  obtain ⟨i,u,f,x,hx⟩ := coordinate T A hn
  let j := Subgroup.inclusion u
  let a : A := ⟨g,ha⟩
  have hc (b : A) : Commute (j a) (j b) :=
    Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp b.property).symm
  have hf : f (j a) ≠ 1 := fun h => hg (congrArg Subtype.val
    (d.central_test T ht f (hc x).symm hx h))
  apply isCyclic_of_injective (f.comp j)
  rw [← MonoidHom.ker_eq_bot_iff]
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro y hy
  exact Subgroup.inclusion_injective u
    ((d.central_test T ht f (hc y) hf hy).trans (map_one j).symm)

end Data

end Parafree.Pro.Homology.Revised.Genus

end

/-!
## The affine action argument with the residual prime left arbitrary
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Genus

universe u v w z b
open MulAction Almost
variable {p : ℕ}

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {F : Type b} [Group F] {π : F →* G} {K : Type u} [Group K] {q : K →* G}

variable {I : Type w} [MulAction G I] {Z : Type z} {W : World G V I Z}
  {H : Subgroup G} {C : ActionLift π V}


open Cuts

theorem primeExtend [Finite Z] (W : World G V I Z) (C : ActionLift π V)
    (hf : NoFiniteSubgroups G) (hp : p.Prime) (hr : ResiduallyP G p) (hπ : Function.Surjective π)
    (n : ℕ) (K : Type u) [Group K] [Group.FG K] (q : K →* G)
    (hi : Function.Injective q) (heq : characterCount K p = n)
    {H : Subgroup G} (hH : H ≤ q.range) (hs : W.Suitable H)
    {ρ : H →* F} (hρ : C.Solves H.subtype ρ) : Extends C q ρ := by
  induction n using Nat.strong_induction_on generalizing K H with
  | h n ih =>
    by_cases hn : (W.tests q H).Nonempty
    · obtain ⟨A,hA,hW⟩ := W.nested_test q hi hn
      obtain ⟨T,act,hc,he⟩ := Orientation.tree hW (hf.of_injective q hi)
      have hd (v : Orientation hW) := T.characterCount_lt hc he (Almost.on_subgroup hr hi)
        hp v (Orientation.no_fixed v)
      refine step W hf hi hπ hW hA T hc he ?_ ?_
      · let v := Orientation.root hW
        obtain ⟨fg,hlt⟩ := hd v
        rw [heq] at hlt
        refine ih _ hlt (stabilizer K v) _ (hi.comp (Subgroup.subtype_injective _))
          rfl ?_ hs hρ
        rintro t ht
        obtain ⟨k,rfl⟩ := hH ht
        exact ⟨⟨k,mem_stabilizer_iff.mpr (root_fixed hW hA.2.1 ht)⟩,rfl⟩
      intro v _
      obtain ⟨fg,hlt⟩ := hd v
      rw [heq] at hlt
      obtain ⟨σ,hσ,_⟩ := ih _ hlt (stabilizer K v) (q.comp (stabilizer K v).subtype)
        (hi.comp (Subgroup.subtype_injective _)) rfl bot_le W.suitable_bot (solves_bot C)
      exact ⟨σ,hσ⟩
    exact extends_no_tests W C hf hi hH hs
      ((Group.fg_iff_subgroup_fg _).mp (Group.fg_range q)) hρ hn


theorem primeEnlarge [Finite Z] (A : Almost.Stage W C)
    (hf : NoFiniteSubgroups G) (hp : p.Prime) (hr : ResiduallyP G p) (hπ : Function.Surjective π)
    (g : G) : ∃ B : Almost.Stage W C, A.Below B ∧ g ∈ B.group := by
  classical
  have hfg : (Subgroup.closure ({g} : Set G)).FG :=
    ⟨{g},by simp⟩
  obtain ⟨U,hu,hfg',hs⟩ := W.suitable_exists (A.fg.sup hfg)
  have hle : A.group ≤ U := le_sup_left.trans hu
  let _ : Group.FG U := (Group.fg_iff_subgroup_fg _).mpr hfg'
  obtain ⟨σ,hσ,he⟩ := primeExtend W C hf hp hr hπ _ U U.subtype
    U.subtype_injective rfl (by rw [Subgroup.subtype_range]; exact hle)
      A.suitable A.solves
  refine ⟨⟨U,hfg',hs,σ,hσ⟩,⟨hle,fun x ha hb => he ⟨x,hb⟩ ha⟩,?_⟩
  have hsub : Subgroup.closure ({g} : Set G) ≤ U := le_sup_right.trans hu
  exact hsub (Subgroup.subset_closure (Set.mem_singleton g))

theorem primeExhaust [Finite Z] [Countable G] (W : World G V I Z) (C : ActionLift π V)
    (hf : NoFiniteSubgroups G) (hp : p.Prime) (hr : ResiduallyP G p) (hπ : Function.Surjective π) :
    ∃ S : ℕ → Almost.Stage W C, (∀ i j, i ≤ j → (S i).Below (S j)) ∧
      ∀ g, ∃ i, g ∈ (S i).group := by
  obtain ⟨enum,henum⟩ := exists_surjective_nat G
  choose grow hg using fun (A : Almost.Stage W C) g => primeEnlarge A hf hp hr hπ g
  let start : Almost.Stage W C := ⟨⊥,Subgroup.FG.bot,W.suitable_bot,1,solves_bot C⟩
  let S : ℕ → Almost.Stage W C := Nat.rec start (fun i A => grow A (enum i))
  refine ⟨S,?_,?_⟩
  · intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Almost.Stage.Below.refl _
    | succ j _ ih => exact ih.trans (hg (S j) (enum j)).1
  intro g
  obtain ⟨i,rfl⟩ := henum g
  exact ⟨i+1,(hg (S i) (enum i)).2⟩

theorem primeSplit [Finite Z] [Countable G] (W : World G V I Z) (C : ActionLift π V)
    (hf : NoFiniteSubgroups G) (hp : p.Prime) (hr : ResiduallyP G p) (hπ : Function.Surjective π) :
    ∃ σ : G →* F, ∀ g, π (σ g) = g := by
  obtain ⟨S,hs,h⟩ := primeExhaust W C hf hp hr hπ
  choose idx hi using h
  let f (g : G) := (S (idx g)).lift ⟨g,hi g⟩
  have he (g : G) (n : ℕ) (hn : g ∈ (S n).group) : f g = (S n).lift ⟨g,hn⟩ := by
    rcases le_total n (idx g) with hle | hle
    · exact (hs _ _ hle).2 g hn (hi g)
    exact ((hs _ _ hle).2 g (hi g) hn).symm
  have hm (g k : G) : f (g*k) = f g * f k := by
    let n := max (idx g) (idx k)
    have hg : g ∈ (S n).group := (hs _ _ (le_max_left _ _)).1 (hi g)
    have hk : k ∈ (S n).group := (hs _ _ (le_max_right _ _)).1 (hi k)
    rw [he _ n ((S n).group.mul_mem hg hk),he _ n hg,he _ n hk]
    exact map_mul (S n).lift ⟨_,hg⟩ ⟨_,hk⟩
  exact ⟨MonoidHom.mk' f hm,fun g => (S (idx g)).solves.proj ⟨_,hi g⟩⟩



theorem primeFree [Finite Z] [Countable G] (W : World G V I Z)
    (hf : NoFiniteSubgroups G) (hp : p.Prime) (hr : ResiduallyP G p)
    (hv : ∀ v : V, IsFreeGroup (stabilizer G v)) : IsFreeGroup G := by
  let π := FreeGroup.lift (fun g : G => g)
  have hπ : Function.Surjective π := fun g => ⟨FreeGroup.of g, FreeGroup.lift_apply_of⟩
  obtain ⟨C⟩ := actionLift_nonempty hπ hv
  obtain ⟨ρ,hρ⟩ := primeSplit W C hf hp hr hπ
  have hi : Function.Injective ρ := Function.LeftInverse.injective (g := π) hρ
  let e : G ≃* ρ.range := MulEquiv.ofBijective ρ.rangeRestrict
    ⟨fun x y h => hi (congrArg Subtype.val h),ρ.rangeRestrict_surjective⟩
  exact IsFreeGroup.ofMulEquiv e.symm

end Parafree.Pro.Homology.Revised.Genus

end

/-!
## Cyclic covers for a group separated at one prime
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Genus

open Fractions Relative Bounds

variable {G H : Type} [Group G] [Group H] {p r : ℕ}
variable {q s : ℕ}

theorem Data.cover [Group.FG G] [Nontrivial G] (d : Data G p r) :
    HasFreeKernelCover G p := by
  obtain ⟨T,ht,_⟩ := d.tower
  let L := T.canonical d.prime
  obtain ⟨A⟩ := finite_family (T.limitModel d.prime L).act
    (fun _ _ hn => d.detects T d.prime ht L hn)
  obtain ⟨m,W,⟨R⟩⟩ := prepare (T.system d.prime L) A
  refine ⟨T.H m,T.open_normal _,by rw [ht]; exact d.series_index m,
    W.W.char,W.W.surjective W.onto,?_⟩
  let _ := countable_fg G
  let _ : NeZero p := ⟨d.prime.ne_zero⟩
  have hi := kernelInclusion_injective W.W.char
  have hf := d.torsionFree.of_injective _ hi
  exact primeFree R.cocycle.world hf d.prime (Almost.on_subgroup d.residual hi)
    (fun v => hf.free_cyclic _ (R.cyclic d.centralizers v))

/-- The fixed-point calculation from Lemma 2.4 needs only the one-prime
lifting property, even if the group is not residually p. -/
theorem controlled_cover [Group.FG G] (h : CountsPLifts.{0,0} G p r)
    (hp : p.Prime) (hr : 0 < r)
    {H : Subgroup G} [H.Normal] {a : ℕ} (ha : H.index = p ^ a)
    {χ : H →* Multiplicative ℤ} (hχ : Function.Surjective χ) [IsFreeGroup χ.ker] :
    Controlled (asRep ZCoeff G (Perm ZCoeff.{0} H)) := by
  let _ : H.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a hp.ne_zero)
  let s := Splitting.choose hχ
  have hs := s.integralShift_injective (h.normal hp hr H ha) hp (Nat.add_pos_left Nat.one_pos _)
  let _ : IsFreeGroup (Splitting.ambientKernel χ) :=
    IsFreeGroup.ofMulEquiv (Splitting.ambientEquiv χ)
  exact controlled_perm s.step (s.step_noFixed hs)

theorem Data.controlled [Group.FG G] [Nontrivial G] (d : Data G p r) :
    ∃ (H : Subgroup G) (a : ℕ), H.index = p ^ a ∧
      Controlled (asRep ZCoeff G (Perm ZCoeff.{0} H)) := by
  obtain ⟨H,hn,⟨a,ha⟩,χ,hχ,hf⟩ := d.cover
  exact ⟨H,a,ha,controlled_cover d.lifts d.prime d.pos ha hχ⟩

theorem two_primes [Group.FG G] [Nontrivial G] (d : Data G p r) (e : Data G q s)
    (hn : p ≠ q) : IntegralHomologyVanishes G := by
  obtain ⟨H,a,ha,cH⟩ := d.controlled
  obtain ⟨J,b,hb,cJ⟩ := e.controlled
  let _ : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a d.prime.ne_zero)
  let _ : J.FiniteIndex := Subgroup.finiteIndex_iff.mpr (hb ▸ pow_ne_zero b e.prime.ne_zero)
  have hc : Nat.Coprime H.index J.index := by
    rw [ha,hb]
    exact ((Nat.coprime_primes d.prime e.prime |>.mpr hn).pow_left a).pow_right b
  exact (Bounds.coprime hc cH cJ).homology

end Parafree.Pro.Homology.Revised.Genus

end
