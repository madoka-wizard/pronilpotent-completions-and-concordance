module

public import Parafree.HmlMovingSubgroup
public import Parafree.PolyOpposite
public import Parafree.RowSpace
public import Parafree.HmlDivisionStabilization
public import Parafree.ProInvariance
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## No nonzero finite vector is fixed by a semilinear shift
-/

noncomputable section

namespace Parafree.Pro.Shift

universe u v w z

open Fractions Finsupp Submodule

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {χ : G →* Multiplicative ℤ} {t : G} {ι : Type w}

theorem orbit (hi : Independent σ χ.ker) (ht : χ t ≠ 1)
    {A : Set D} (hA : A.Finite) (h1 : 1 ∈ A)
    (h : ∀ a ∈ A, σ t * a ∈ span (hull σ χ.ker) A) : False := by
  let V := span (hull σ χ.ker) A
  have stable {x : D} (hx : x ∈ V) : σ t * x ∈ V := by
    induction hx using Submodule.span_induction with
    | mem a ha => exact h a ha
    | zero => rw [mul_zero];exact V.zero_mem
    | add a b _ _ ha hb => rw [mul_add];exact V.add_mem ha hb
    | smul b a _ ha =>
      change σ t * (b.val * a) ∈ V
      rw [← mul_assoc,move_across σ t b.val,mul_assoc]
      exact V.smul_mem (⟨_,conj_mem t b.property⟩ : hull σ χ.ker) ha
  let _ := hA.to_subtype
  refine @not_finite ℕ _ ?_
  apply LinearIndependent.finite_of_le_span_finite _ (Coherence.power_independent hi ht) A
  rintro _ ⟨i,rfl⟩
  change σ (t^i) ∈ V
  induction i with
  | zero => rw [pow_zero,map_one];exact subset_span h1
  | succ i ih => rw [pow_succ',map_mul];exact stable ih

open MulOpposite

theorem no_fixed (hi : Independent σ χ.ker) (ht : χ t ≠ 1)
    (u : ι → ι →₀ D) (hu : ∀ i j, u i j ∈ hull σ χ.ker)
    (c : ι →₀ D) (he : linearCombination D (fun i => σ t • u i) c = c) : c = 0 := by
  classical
  by_contra hn
  obtain ⟨a,ha⟩ := Finsupp.ne_iff.mp hn
  have hne : c a ≠ 0 := ha
  let T := reverseAct σ
  let b (i : ι) := op (c i) * (op (c a))⁻¹
  let A := b '' (c.support : Set ι)
  have hA : A.Finite := c.support.finite_toSet.image _
  have h1 : (1 : Dᵐᵒᵖ) ∈ A :=
    ⟨a,Finsupp.mem_support_iff.mpr hne,mul_inv_cancel₀ ((op_ne_zero_iff _).mpr hne)⟩
  apply orbit hi.opposite ht hA h1
  rintro _ ⟨j,_,rfl⟩
  have hc : ∑ i ∈ c.support, c i * (σ t * (u i j)) = c j := by
    have hh := DFunLike.congr_fun he j
    rw [linearCombination_apply,Finsupp.sum,Finsupp.finsetSum_apply] at hh
    simpa only [Finsupp.smul_apply,smul_eq_mul] using hh
  let V := span (hull T χ.ker) A
  change T t * (op (c j) * (op (c a))⁻¹) ∈ V
  have op_sum (f : ι → D) : op (∑ i ∈ c.support, f i) = ∑ i ∈ c.support, op (f i) :=
    map_sum opAddEquiv f c.support
  rw [← hc,op_sum,Finset.sum_mul,Finset.mul_sum]
  apply sum_mem
  intro i hmem
  have hev : op (σ t) = T t⁻¹ := by simp [T,reverseAct]
  rw [op_mul,op_mul,hev]
  simp only [← mul_assoc]
  rw [move_across T t (op (u i j)),mul_assoc _ (T t) (T t⁻¹),← map_mul]
  have hh : T (t*t⁻¹) = 1 := by rw [mul_inv_cancel,map_one]
  rw [hh,mul_one,mul_assoc]
  exact V.smul_mem (⟨_,conj_mem t (hull_op (hu i j))⟩ : hull T χ.ker)
    (show b i ∈ V from subset_span ⟨_,hmem,rfl⟩)

end Parafree.Pro.Shift

end

/-!
## Solving the difference equation on the dual of a projective module
-/

noncomputable section

namespace Parafree.Pro.Shift

universe u v w z

open Fractions Finsupp Submodule

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {χ : G →* Multiplicative ℤ} {t : G} {ι : Type w}

variable {R : Type*} [Ring R] {ρ : R →+* D}
  {V : Type w} [AddCommGroup V] [Module R V]
  {Y : Type z} [AddCommGroup Y] [Module D Y]

theorem evaluating (f : V →ₛₗ[ρ] Y) (v : V →₀ R) :
    linearCombination D (fun i => f i) (transport ρ v) =
      f (linearCombination R (id : V → V) v) := by
  induction v using Finsupp.induction_linear with
  | zero =>
    have h : transport ρ (0 : V →₀ R) = 0 := by ext;simp [transport_apply]
    rw [h,map_zero,map_zero,map_zero]
  | add v w hv hw => rw [transport_add,map_add,hv,hw,map_add,map_add f]
  | single i r =>
    rw [transport_single,linearCombination_single,linearCombination_single,map_smulₛₗ]
    rfl

theorem solve (hi : Independent σ χ.ker) (ht : χ t ≠ 1)
    (hρ : ρ.range ≤ (hull σ χ.ker).toSubring)
    (hp : Module.Projective R V) (T : V → V)
    (hT : ∀ {Y : Type (max w v)} [AddCommGroup Y] [Module D Y] (s : V →ₛₗ[ρ] Y),
      ∃ U : V →ₛₗ[ρ] Y, ∀ x, U x = σ t • s (T x)) (q : V →ₛₗ[ρ] D) :
    ∃ l : V →ₛₗ[ρ] D, ∀ x, σ t * l (T x) - l x = q x := by
  obtain ⟨s,hs⟩ := Module.projective_def.mp hp
  let v := DScalar.emb ρ s
  obtain ⟨U,hU⟩ := hT v
  let N := linearCombination D (fun i => σ t • v (T i))
  have hv (x) : N (v x) = σ t • v (T x) := by
    have hu : (fun i => σ t • v (T i)) = ⇑U := funext (fun i => (hU i).symm)
    unfold N
    rw [hu]
    exact (evaluating U (s x)).trans ((congrArg U (hs x)).trans (hU x))
  have hinj : LinearMap.ker (N - LinearMap.id) = ⊥ := by
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot]
    exact no_fixed hi ht (fun i => v (T i))
      (fun i j => hρ ⟨s (T i) j,rfl⟩) x (sub_eq_zero.mp (LinearMap.mem_ker.mp hx))
  obtain ⟨W,hW⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  let Q := linearCombination D (fun i => q i)
  let L := Q.comp W
  refine ⟨L.comp v,fun x => ?_⟩
  change σ t • L (v (T x)) - L (v x) = _
  rw [← map_smul,← hv,← map_sub]
  have hw : W (N (v x) - v x) = v x := DFunLike.congr_fun hW _
  change Q (W _) = _
  rw [hw]
  exact (evaluating q (s x)).trans (congrArg q (hs x))

end Parafree.Pro.Shift

end

/-!
## Restriction to the kernel and conjugation of coefficients
-/

noncomputable section

namespace Parafree.Pro.Shift

universe u v w z

open Fractions Finsupp Submodule

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {χ : G →* Multiplicative ℤ} {t : G} {ι : Type w}

open Relative
open scoped MonoidAlgebra

variable {k : Type z} [CommRing k] {H : Subgroup G} [H.Normal]
  {V : Type w} [AddCommGroup V] [Module k[G] V]

theorem change_coeff (g : G) (r : k[H]) :
    ∃ r' : k[H], unitVec k g * coeffMap k H.subtype r =
      coeffMap k H.subtype r' * unitVec k g := by
  induction r using MonoidAlgebra.induction_on with
  | of a =>
    let b : H := ⟨g*a.val*g⁻¹,Subgroup.Normal.conj_mem inferInstance _ a.property _⟩
    refine ⟨unitVec k b,?_⟩
    change unitVec k g * coeffMap _ _ (unitVec k a) = _
    rw [coeffMap_vec,coeffMap_vec,← unitVec_mul,← unitVec_mul]
    exact congrArg (unitVec k) (inv_mul_cancel_right _ _).symm
  | add x y hx hy =>
    obtain ⟨x',hx'⟩ := hx
    obtain ⟨y',hy'⟩ := hy
    exact ⟨x'+y',by rw [map_add,map_add,mul_add,add_mul,hx',hy']⟩
  | smul a x hx =>
    obtain ⟨y,hy⟩ := hx
    refine ⟨a • y,?_⟩
    rw [Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,coeffMap_cast,
      ← mul_assoc,← Algebra.commutes a (unitVec k g),mul_assoc,hy,mul_assoc]

def shifted (H : Subgroup G) (t : G) (x : Res k H.subtype V) : Res k H.subtype V :=
  Res.of k H.subtype (unitVec k t⁻¹ • (Res.of k H.subtype).symm x)

theorem shift_linear (ρ : k[G] →+* D) (t : G)
    {Y : Type*} [AddCommGroup Y] [Module D Y]
    (s : Res k H.subtype V →ₛₗ[ρ.comp (coeffMap k H.subtype)] Y) :
    ∃ U : Res k H.subtype V →ₛₗ[ρ.comp (coeffMap k H.subtype)] Y,
      ∀ x, U x = ρ (unitVec k t) • s (shifted H t x) := by
  let c := coeffMap k H.subtype
  let a := ρ (unitVec k t)
  have hc : a * ρ (unitVec k t⁻¹) = 1 := by
    unfold a
    rw [← map_mul,← unitVec_mul,mul_inv_cancel,unitVec_one,map_one]
  refine ⟨{ toFun := fun x => a • s (shifted H t x)
            map_add' := ?_
            map_smul' := ?_ },fun _ => rfl⟩
  · intro x y
    simp only [shifted,map_add,smul_add]
  intro r x
  obtain ⟨r',he⟩ := change_coeff t⁻¹ r
  have hh : shifted H t (r • x) = r' • shifted H t x := by
    obtain ⟨x,rfl⟩ := Res.of_onto k H.subtype x
    change Res.of k H.subtype (unitVec k t⁻¹ • (c r • x)) =
      Res.of k H.subtype (c r' • (unitVec k t⁻¹ • x))
    rw [← mul_smul,← mul_smul,he]
  have h' : a * ρ (c r') = ρ (c r) * a := by
    have hu : ρ (unitVec k t⁻¹) * a = 1 := by
      unfold a
      rw [← map_mul,← unitVec_mul,inv_mul_cancel,unitVec_one,map_one]
    have hm : ρ (unitVec k t⁻¹) * ρ (c r) = ρ (c r') * ρ (unitVec k t⁻¹) :=
      by rw [← map_mul,← map_mul,he]
    calc
      _ = a * (ρ (c r') * ρ (unitVec k t⁻¹)) * a := by rw [mul_assoc,mul_assoc,hu,mul_one]
      _ = _ := by rw [← hm,← mul_assoc,hc,one_mul]
  rw [hh,map_smulₛₗ s,← mul_smul,← mul_smul]
  exact congrArg (· • s (shifted H t x)) h'

end Parafree.Pro.Shift

end

/-!
## Cyclic dual correction for representations over a prime field
-/

noncomputable section

namespace Parafree.Pro.Shift

universe u v w z

open Fractions Finsupp Submodule

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {χ : G →* Multiplicative ℤ} {t : G} {ι : Type w}

open Relative
open scoped MonoidAlgebra

variable {p : ℕ} {M : Model G p}
  {V : Type w} [AddCommGroup V] [Module (GroupRing G p) V]

theorem model_solve (hp : p.Prime) (hi : Independent M.act χ.ker) (ht : χ t ≠ 1)
    (hV : Module.Projective (GroupRing χ.ker p) (Res (ZMod p) χ.ker.subtype V))
    (q : Res (ZMod p) χ.ker.subtype V →ₛₗ[M.on χ.ker] M.D) :
    ∃ l : Res (ZMod p) χ.ker.subtype V →ₛₗ[M.on χ.ker] M.D, ∀ x,
      M.act t * l (shifted χ.ker t x) - l x = q x := by
  apply solve hi ht _ hV _ _ q
  · rintro _ ⟨r,rfl⟩
    exact M.on_mem_hull _ hp r
  · intro Y _ _ s
    exact shift_linear M.ρ t s

end Parafree.Pro.Shift

end

/-!
## From invariance by the kernel and one lift to semilinearity on the whole group ring
-/

noncomputable section

namespace Parafree.Pro.Shift

universe u v w z b

open Fractions Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {χ : G →* Multiplicative ℤ}
  {p : ℕ} {M : Model G p}
  {V : Type w} [AddCommGroup V] [Module (GroupRing G p) V]
  {W : Type z} [AddCommGroup W] [Module (GroupRing G p) W]

theorem generated {k : Type b} [CommRing k]
    {X : Type w} [AddCommGroup X] [Module k[G] X]
    {Y : Type z} [AddCommGroup Y] [Module k[G] Y]
    (s : Splitting χ) (f : X → Y)
    (hk : ∀ g ∈ χ.ker, ∀ x, f (unitVec k g • x) = unitVec k g • f x)
    (ht : ∀ x, f (unitVec k s.t • x) = unitVec k s.t • f x) :
    ∀ (g : G) x, f (unitVec k g • x) = unitVec k g • f x := by
  let H : Subgroup G :=
    { carrier := {g | ∀ x, f (unitVec k g • x) = unitVec k g • f x}
      one_mem' := by intro x;rw [unitVec_one,one_smul,one_smul]
      mul_mem' := by
        intro a b ha hb x
        rw [unitVec_mul,mul_smul,mul_smul,ha,hb]
      inv_mem' := by
        intro a ha x
        have h := ha (unitVec k a⁻¹ • x)
        rw [← mul_smul,← unitVec_mul,mul_inv_cancel,unitVec_one,one_smul] at h
        rw [h,← mul_smul,← unitVec_mul,inv_mul_cancel,unitVec_one,one_smul] }
  intro g
  change g ∈ H
  rw [← s.reconstruct g]
  exact H.mul_mem (hk _ (s.part g).property) (H.zpow_mem ht _)

abbrev Over (M : Model G p) (χ : G →* Multiplicative ℤ) (V : Type w)
    [AddCommGroup V] [Module (GroupRing G p) V] :=
  Res (ZMod p) χ.ker.subtype V →ₛₗ[M.on χ.ker] M.D

def down (χ : G →* Multiplicative ℤ) (f : V →ₛₗ[M.ρ] M.D) : Over M χ V where
  toFun x := f ((Res.of (ZMod p) χ.ker.subtype).symm x)
  map_add' x y := map_add f _ _
  map_smul' a x := map_smulₛₗ f (coeffMap (ZMod p) χ.ker.subtype a) _

theorem extend (s : Splitting χ) (q : Over M χ V)
    (h : ∀ x, M.act s.t * q (shifted χ.ker s.t x) = q x) :
    ∃ f : V →ₛₗ[M.ρ] M.D, ∀ x, f x = q (Res.of (ZMod p) χ.ker.subtype x) := by
  let f : V →+ M.D := q.toAddMonoidHom.comp (Res.of (ZMod p) χ.ker.subtype).toAddMonoidHom
  letI : Module (GroupRing G p) M.D := Module.compHom M.D M.ρ
  have hk (g) (hg : g ∈ χ.ker) (x : V) :
      f (unitVec (ZMod p) g • x) = unitVec (ZMod p) g • f x := by
    let a : χ.ker := ⟨g,hg⟩
    change q (Res.of _ _ (unitVec _ (χ.ker.subtype a) • x)) = M.act g * f x
    rw [← Res.vec,map_smulₛₗ q,smul_eq_mul,M.on_reg]
    rfl
  have ht (x : V) : f (unitVec (ZMod p) s.t • x) = unitVec (ZMod p) s.t • f x := by
    have hh := h (Res.of _ _ (unitVec (ZMod p) s.t • x))
    change M.act s.t * f (unitVec (ZMod p) s.t⁻¹ • (unitVec (ZMod p) s.t • x)) =
      f (unitVec (ZMod p) s.t • x) at hh
    rw [← mul_smul,← unitVec_mul,inv_mul_cancel,unitVec_one,one_smul] at hh
    exact hh.symm
  have hc (a : ZMod p) (x : V) :
      f (algebraMap (ZMod p) (GroupRing G p) a • x) =
        algebraMap (ZMod p) (GroupRing G p) a • f x := by
    change q (Res.of _ _ (algebraMap _ _ a • x)) =
      M.ρ (algebraMap _ _ a) * f x
    rw [← Res.cast,map_smulₛₗ q,smul_eq_mul]
    change M.ρ (coeffMap _ _ _) * f x = _
    rw [coeffMap_cast]
  exact ⟨{ toFun := f
           map_add' := map_add f
           map_smul' := check_units f (generated s f hk ht) hc },fun _ => rfl⟩

end Parafree.Pro.Shift

end

/-!
## Correcting a kernel-linear extension while keeping prescribed values on the kernel of a quotient
-/

noncomputable section

namespace Parafree.Pro.Shift

universe u v w z b

open Fractions Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {χ : G →* Multiplicative ℤ}
  {p : ℕ} {M : Model G p}
  {V : Type w} [AddCommGroup V] [Module (GroupRing G p) V]
  {W : Type z} [AddCommGroup W] [Module (GroupRing G p) W]

variable (s : Splitting χ)

theorem shift_natural (f : V →ₗ[GroupRing G p] W) (x : Res (ZMod p) χ.ker.subtype V) :
    Res.map χ.ker.subtype f (shifted χ.ker s.t x) =
      shifted χ.ker s.t (Res.map χ.ker.subtype f x) := by
  obtain ⟨x,rfl⟩ := Res.of_onto _ _ x
  exact congrArg (Res.of (ZMod p) χ.ker.subtype) (map_smul f (unitVec (ZMod p) s.t⁻¹) x)

theorem correct (hp : p.Prime) (hi : Independent M.act χ.ker)
    (f : V →ₗ[GroupRing G p] W) (hf : Function.Surjective f)
    (hW : Module.Projective (GroupRing χ.ker p) (Res (ZMod p) χ.ker.subtype W))
    (l : Over M χ V) (hl : ∀ x, Res.map χ.ker.subtype f x = 0 →
      M.act s.t * l (shifted χ.ker s.t x) = l x) :
    ∃ a : V →ₛₗ[M.ρ] M.D, ∀ x, f x = 0 → a x = l (Res.of _ _ x) := by
  let F := Res.map χ.ker.subtype f
  letI := hW
  obtain ⟨b,hb⟩ := F.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Res.surj χ.ker.subtype hf))
  have hr (x) : F (b x) = x := DFunLike.congr_fun hb _
  obtain ⟨u,hu⟩ := shift_linear M.ρ s.t l
  let d : Over M χ V := u-l
  have hd (x) : d x = M.act s.t * l (shifted χ.ker s.t x) - l x := by
    exact congrArg (· - l x) (hu x)
  let q : Over M χ W := d.comp b
  have hq (x) : q (F x) = d x := by
    have hz : d (b (F x) - x) = 0 := by
      rw [hd,hl _ (show F _ = 0 by rw [map_sub,hr,sub_self]),sub_self]
    exact sub_eq_zero.mp ((map_sub d _ _).symm.trans hz)
  have ht : χ s.t ≠ 1 := by
    intro he
    have hn := s.ht
    rw [he,toAdd_one] at hn
    exact zero_ne_one hn
  obtain ⟨g,hg⟩ := model_solve hp hi ht hW q
  let L : Over M χ V := l - g.comp F
  have hL (x) : M.act s.t * L (shifted χ.ker s.t x) = L x := by
    have hu := hg (F x)
    rw [hq,hd] at hu
    change M.act s.t * (l _ - g (F (shifted χ.ker s.t x))) = l x - g (F x)
    rw [show F (shifted χ.ker s.t x) = shifted χ.ker s.t (F x) from shift_natural s f x,
      mul_sub]
    rw [← sub_eq_zero,sub_sub_sub_comm,← hu,sub_self]
  obtain ⟨a,ha⟩ := extend s L hL
  refine ⟨a,fun x hx => ?_⟩
  have he : F (Res.of _ _ x) = 0 := by
    rw [show F = Res.map χ.ker.subtype f from rfl,Res.map_of,hx,map_zero]
  rw [ha]
  change l _ - g (F _) = _
  rw [he,map_zero,sub_zero]

end Parafree.Pro.Shift

end

/-!
## The dual extension property over a cyclic quotient
-/

noncomputable section

namespace Parafree.Pro.Shift

universe u v w z b

open Fractions Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {χ : G →* Multiplicative ℤ}
  {p : ℕ} {M : Model G p}
  {V : Type w} [AddCommGroup V] [Module (GroupRing G p) V]
  {W : Type z} [AddCommGroup W] [Module (GroupRing G p) W]

theorem dual_onto (s : Splitting χ) (hp : p.Prime) (hi : Independent M.act χ.ker)
    (f : V →ₗ[GroupRing G p] W) (hf : Function.Surjective f)
    (hW : Module.Projective (GroupRing χ.ker p) (Res (ZMod p) χ.ker.subtype W)) :
    DualOnto M.ρ f.ker := by
  intro g
  let F := Res.map χ.ker.subtype f
  let _ := hW
  obtain ⟨b,hb⟩ := F.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Res.surj χ.ker.subtype hf))
  let a := Res.of (ZMod p) χ.ker.subtype (X := V)
  let r := LinearMap.id - b.comp F
  have hr (x) : f (a.symm (r x)) = 0 := by
    change F (r x) = 0
    change F (x - b (F x)) = 0
    rw [map_sub,show F (b (F x)) = F x from DFunLike.congr_fun hb _,sub_self]
  let r' : Res (ZMod p) χ.ker.subtype V →ₗ[GroupRing χ.ker p]
      Res (ZMod p) χ.ker.subtype f.ker :=
    { toFun := fun x => Res.of _ _ ⟨a.symm (r x),hr x⟩
      map_add' := by
        intro x y
        change (⟨a.symm (r (x+y)),hr _⟩ : f.ker) = _ + _
        exact Subtype.ext (map_add r _ _)
      map_smul' := by
        intro u x
        apply (Res.of (ZMod p) χ.ker.subtype (X := f.ker)).symm.injective
        exact Subtype.ext (map_smul r _ _) }
  let l : Over M χ V := (down χ g).comp r'
  have hl (x : f.ker) : l (a x.val) = g x := by
    have hz : F (a x.val) = 0 := x.property
    have he : a.symm (r (a x.val)) = x.val := by
      change a.symm (a x.val - b (F (a x.val))) = _
      rw [hz,map_zero,sub_zero,AddEquiv.symm_apply_apply]
    exact congrArg g (Subtype.ext he)
  have hc (x) (hx : F x = 0) : M.act s.t * l (shifted χ.ker s.t x) = l x := by
    let y : f.ker := ⟨a.symm x,hx⟩
    change M.act s.t * l (a (unitVec (ZMod p) s.t⁻¹ • y : f.ker).val) = l (a y.val)
    rw [hl,hl,map_smulₛₗ g]
    change M.act s.t * (M.act s.t⁻¹ * g y) = g y
    rw [← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]
  obtain ⟨L,hL⟩ := correct s hp hi f hf hW l hc
  exact ⟨L,fun x => (hL _ x.property).trans (hl x)⟩

end Parafree.Pro.Shift

end
