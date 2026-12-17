module

public import Parafree.HmlTranslateSection
public import Parafree.AffineFreeness
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## A finite matrix presentation with free translates is projective
-/

noncomputable section

namespace Parafree.Pro.Translate

universe u v w z

open Relative
open scoped MonoidAlgebra

variable {K : Type u} [Group K] {B : Subgroup K} {k : Type v} [Field k] {n : ℕ}
  {X : Type w} [AddCommGroup X] [Module k X] [Module k[K] X] [IsScalarTower k k[K] X]
  {Y : Type z} [AddCommGroup Y] [Module k Y] [Module k[K] Y] [IsScalarTower k k[K] Y]


theorem extend_section {f : Row k K n →ₗ[k[K]] X} (hf : Function.Surjective f)
    (h : Supports B f.ker) (q : Y →ₗ[k[K]] X)
    (w : X →ₗ[k] Y) (hw : invariant B.subtype w) (hs : ∀ x, q (w x) = x) :
    ∃ r : X →ₗ[k[K]] Y, q.comp r = LinearMap.id := by
  let e := Pi.basisFun k[K] (Fin n)
  let a := e.constr ℕ (fun i => w (f (e i)))
  have he (i) : a (e i) = w (f (e i)) := e.constr_basis _ _ _
  have hh (v) (hv : v ∈ supported k B n) : a v = w (f v) := by
    induction hv using Submodule.span_induction with
    | mem _ hv =>
      obtain ⟨i,b,hb,rfl⟩ := hv
      have hi : e i = basisVec k i (1 : K) := by simp [e,basisVec]; rfl
      have hbi : basisVec k i b = unitVec k b • e i := by rw [hi,basis_move,mul_one]
      rw [hbi,map_smul,he,map_smul]
      exact ((invariant_iff _ _).mp hw ⟨b,hb⟩ _).symm
    | zero => rw [map_zero,map_zero,map_zero]
    | add x y _ _ ih ik => rw [map_add,map_add,map_add,ih,ik]
    | smul c x _ ih => rw [a.map_smul_of_tower,f.map_smul_of_tower,map_smul,ih]
  have hk : f.ker ≤ a.ker := by
    obtain ⟨E,hE,he⟩ := h
    rw [← hE]
    apply Submodule.span_le.mpr
    intro x hx
    have hz : f x = 0 := LinearMap.mem_ker.mp (hE ▸ Submodule.subset_span hx)
    exact (hh x (he hx)).trans ((congrArg w hz).trans (map_zero _))
  let r := (f.ker.liftQ a hk).comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap
  have hc : q.comp a = f := by
    apply e.ext
    intro i
    rw [LinearMap.comp_apply,he,hs]
  refine ⟨r,LinearMap.ext fun x => ?_⟩
  obtain ⟨v,rfl⟩ := hf x
  unfold r
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply,Submodule.liftQ_apply]
  exact DFunLike.congr_fun hc v

theorem projective (hf : Band.FiniteMatrix k[K] X)
    (hm : ∀ B : Subgroup K, B.FG → ∃ (α : K ≃* K) (A : X ≃ₗ[k] X),
      (∀ g x, A (unitVec k g • x) = unitVec k (α g) • A x) ∧
      ∀ q : K ⧸ B.map α.toMonoidHom, ∀ b : B, b.val • q = q → b = 1) :
    Module.Projective k[K] X := by
  obtain ⟨n,f,hf,hk⟩ := hf
  obtain ⟨B,hB,h⟩ := finite_support hk
  obtain ⟨α,A,ha,hfree⟩ := hm B hB
  apply Module.Projective.of_lifting_property''
  intro q hq
  obtain ⟨w,hw,hs⟩ := section_on_subgroup hf h α A ha hfree q hq
  exact extend_section hf h q w hw hs

end Parafree.Pro.Translate

end

/-!
## Moving the presentation inside the free kernel of a character
-/

noncomputable section

namespace Parafree.Pro.Translate

universe u v w z

open Relative
open scoped MonoidAlgebra

variable {K : Type u} [Group K] {B : Subgroup K} {k : Type v} [Field k] {n : ℕ}
  {X : Type w} [AddCommGroup X] [Module k X] [Module k[K] X] [IsScalarTower k k[K] X]
  {Y : Type z} [AddCommGroup Y] [Module k Y] [Module k[K] Y] [IsScalarTower k k[K] Y]


open Fractions Coherence

variable {G : Type u} [Group G] {U : Subgroup G} {χ : U →* Multiplicative ℤ}
  {W : Type w} [AddCommGroup W] [Module k W] [Module k[G] W] [IsScalarTower k k[G] W]

def move (t : G) : W ≃ₗ[k] W where
  toFun x := unitVec k t • x
  invFun x := unitVec k t⁻¹ • x
  map_add' _ _ := smul_add _ _ _
  map_smul' c x := scalar_swap _ _ _
  left_inv x := by dsimp only; rw [← mul_smul,← unitVec_mul,inv_mul_cancel,unitVec_one,one_smul]
  right_inv x := by dsimp only; rw [← mul_smul,← unitVec_mul,mul_inv_cancel,unitVec_one,one_smul]

def moveBy (s : Splitting χ) (n : ℕ) :
    Res k (kernelInclusion χ) W ≃ₗ[k] Res k (kernelInclusion χ) W :=
  (Res.base k (kernelInclusion χ)).symm.trans
    ((move (k := k) (s.t.val^n)).trans (Res.base k _))

theorem moveBy_smul (s : Splitting χ) (n : ℕ) (g : χ.ker)
    (x : Res k (kernelInclusion χ) W) :
    moveBy s n (unitVec k g • x) = unitVec k ((action s ^ n) g) • moveBy s n x := by
  obtain ⟨v,rfl⟩ := Res.of_onto k (kernelInclusion χ) x
  have he : kernelInclusion χ ((action s ^ n) g) =
      s.t.val^n * kernelInclusion χ g * (s.t.val^n)⁻¹ := by
    simpa [kernelInclusion] using congrArg Subtype.val (action_pow s n g)
  rw [Res.vec]
  change Res.of k (kernelInclusion χ)
    (unitVec k (s.t.val^n) • unitVec k (kernelInclusion χ g) • v) =
    unitVec k ((action s ^ n) g) • Res.of k (kernelInclusion χ) (unitVec k (s.t.val^n) • v)
  rw [Res.vec,← mul_smul,← mul_smul,← unitVec_mul,← unitVec_mul,he,inv_mul_cancel_right]

theorem kernel_projective {α G : Type} [Group G] [Group.FG G] [Nontrivial G]
    {e : G →* P α} {p : ℕ} {M : Model G p} (h : Compatible e M)
    {H : Subgroup G} (hf : H.FG) (hi : Function.Bijective (Derivative.toTop M H)) :
    ∃ C : Band.Setup M, Module.Projective (GroupRing C.L.W.char.ker p)
      (Band.Local C.L (Pro.Rel (ZMod p) H)) := by
  have : Fact p.Prime := ⟨h.prime⟩
  obtain ⟨C,hC⟩ := Fox.finite_at_kernel h hf hi
  refine ⟨C,projective hC ?_⟩
  intro B hB
  let s := Splitting.choose (C.L.W.surjective C.L.onto)
  obtain ⟨d,_,hd⟩ := h.moving_subgroup C.R s hB
  exact ⟨action s ^ d,moveBy s d,moveBy_smul s d,hd d le_rfl⟩

end Parafree.Pro.Translate

end

/-!
## Projective dimension over both coefficient rings, Proposition 3.3
-/

noncomputable section

namespace Parafree.Pro

universe u

open Fractions Relative CategoryTheory Bounds
open scoped MonoidAlgebra

attribute [local instance] FreeCocycle.coordAction

theorem affine_of_projective {G K : Type u} [Group G] [Group K] {p : ℕ} (hp : p.Prime)
    (i : K →* G) (H : Subgroup G)
    (h : Module.Projective (GroupRing K p) (Res (ZMod p) i (Pro.Rel (ZMod p) H))) :
    Nonempty (AffineImage i H) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let X := Res (ZMod p) i (Pro.Rel (ZMod p) H)
  obtain ⟨l,hl⟩ := Module.projective_def.mp h
  let d (g : G) := l (rd (ZMod p) i H g)
  have he (k : K) (g : G) : d (i k*g) = d (i k) + regular K p k • d g := by
    unfold d
    rw [rd_mul,map_add,map_smul]
  let c : FreeCocycle K p X :=
    { val := fun k => d (i k)
      mul := fun g h => by rw [map_mul,he] }
  let v (g : G) : c.Vertex := ⟨d g⟩
  refine ⟨⟨_,_,_,c.world,v,fun g t => ?_,fun k g => ?_⟩⟩
  · constructor
    · intro h
      have hh : rd (ZMod p) i H g = rd (ZMod p) i H t :=
        hl.injective (congrArg FreeCocycle.Vertex.coord h)
      exact dr_inj ((Res.of (ZMod p) i).injective hh)
    exact fun h => FreeCocycle.Vertex.ext (congrArg l (rd_eq _ _ h))
  exact FreeCocycle.Vertex.ext ((he k g).trans (add_comm _ _))

variable {α G : Type} [Group G] {e : G →* P α} {p : ℕ} {M : Model G p}
  {A : Subgroup G} [Group.FG G]

theorem relative_pd (k : Type) [CommRing k] (h : Compatible e M) (hf : A.FG)
    (hi : Function.Bijective (Derivative.toTop M A)) :
    HasProjectiveDimensionLT (asRep k G (Pro.Rel k A)) 2 := by
  classical
  rcases subsingleton_or_nontrivial G with ht|ht
  · have he : dClosure M.act A = A :=
      le_antisymm (fun x _ => Subsingleton.elim (1 : G) x ▸ A.one_mem) (le_closure _ _)
    rw [← he]
    exact Dimension.relative_dimension k h A
  obtain ⟨C,hC⟩ := Translate.kernel_projective h hf hi
  obtain ⟨E⟩ := affine_of_projective h.prime (Band.Root C.L) A hC
  have : Countable G := countable_fg G
  have hi' := kernelInclusion_injective C.L.W.char
  have hr := residual_sub h.injective
  let _ := kernel_free h.injective C.R
  have hp := E.projective k
    ((noFiniteSubgroups_of_residually_all_primes hr).of_injective _ hi')
    (Almost.on_subgroup (hr 2 Nat.prime_two) hi')
  exact Dimension.lemma31 h.injective (C.L.W.surjective C.L.onto) hp

theorem proposition33 (h : Compatible e M) (hf : A.FG)
    (hi : Function.Bijective (Derivative.toTop M A)) :
    (∀ (k : Type) [CommRing k], HasProjectiveDimensionLT (asRep k G (Pro.Rel k A)) 2) ∧
    Subsingleton (DScalar.Space M.ρ (Pro.Rel (ZMod p) A)) ∧
    DScalar.FirstVanishes M.ρ (Pro.Rel (ZMod p) A) :=
  ⟨fun k _ => relative_pd k h hf hi,Derivative.formula8 h hi⟩

end Parafree.Pro

end
