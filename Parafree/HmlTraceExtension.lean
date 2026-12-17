module

public import Parafree.OpenCoordinates
public import Parafree.PolyOpposite
public import Parafree.HmlShiftFunctional
public import Parafree.WeightAxis
public import Parafree.ProTreeModule
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## A left-coset projection using the opposite division ring
-/

noncomputable section

namespace Parafree.Pro.Average

universe u v w z

open Fractions MulOpposite Finsupp

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} [H.Normal] [H.FiniteIndex] {x y : D}

def pick (σ : G →* D) (H : Subgroup G) (x : D) : D :=
  unop (Independent.proj (reverseAct σ) H (op x))

variable (hi : Independent σ H)

include hi

theorem pick_zero : pick σ H 0 = 0 := by
  rw [pick,op_zero,hi.opposite.proj_zero,unop_zero]

theorem pick_add (hx : x ∈ hull σ ⊤) (hy : y ∈ hull σ ⊤) :
    pick σ H (x+y) = pick σ H x + pick σ H y := by
  rw [pick,op_add,hi.opposite.proj_add (hull_op hx) (hull_op hy),unop_add]
  rfl

theorem pick_mul (hx : x ∈ hull σ ⊤) (hy : y ∈ hull σ H) :
    pick σ H (y*x) = y*pick σ H x := by
  rw [pick,op_mul,hi.opposite.proj_mul_right (hull_op hx) (hull_op hy),unop_mul]
  rfl

theorem pick_sum [Fintype (G ⧸ H)] (r : G ⧸ H → G)
    (hr : ∀ g, ∃ t, ∃ h ∈ H, g = h*r t) (hx : x ∈ hull σ ⊤) :
    ∑ i, σ (r i)⁻¹ * pick σ H (σ (r i) * x) = x := by
  apply op_injective
  have eq (f : (G ⧸ H) → D) : op (∑ i, f i) = ∑ i, op (f i) :=
    map_sum opAddEquiv f Finset.univ
  rw [eq]
  have h := hi.opposite.restore r hr (hull_op hx)
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [op_mul,pick,op_unop,op_mul,show op (σ (r i)) = reverseAct σ (r i)⁻¹ by
    simp [reverseAct]]
  rfl

end Parafree.Pro.Average

end

/-!
## A normalized trace on any containing division ring
-/

noncomputable section

namespace Parafree.Pro.Average

universe u v w z

open Fractions MulOpposite Finsupp

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} [H.Normal] [H.FiniteIndex] {x y : D}

variable (hi : Independent σ H)

include hi

theorem projection [Fintype (G ⧸ H)] (r : G ⧸ H → G)
    (hr : ∀ g, ∃ t, ∃ h ∈ H, g = h*r t) :
    ∃ P : D →+ D, (∀ a ∈ hull σ H, ∀ x, P (a*x) = a*P x) ∧
      ∀ x, ∑ i, σ (r i)⁻¹ * P (σ (r i)*x) = x := by
  classical
  let K := hull σ ⊤
  let b := Module.Basis.ofVectorSpace K D
  let I := ↥(Module.Basis.ofVectorSpaceIndex K D)
  let c (i : I) (z : K) := pick σ H z.val * b i
  have cz (i) : c i 0 = 0 := by
    change pick σ H 0 * b i = 0
    rw [pick_zero hi,zero_mul]
  let P : D →+ D :=
    { toFun := fun x => (b.repr x).sum c
      map_zero' := by rw [map_zero];rfl
      map_add' := by
        intro x y
        rw [map_add]
        apply Finsupp.sum_add_index' cz
        intro i a d
        change pick σ H (a.val+d.val) * b i = _
        rw [pick_add hi a.property d.property,add_mul] }
  have sm (a : D) (ha : a ∈ K) (x : D) :
      P (a*x) = ∑ i ∈ (b.repr x).support, pick σ H (a * (b.repr x i).val) * b i := by
    let u : K := ⟨a,ha⟩
    change (b.repr (u • x)).sum c = _
    rw [map_smul,Finsupp.sum_smul_index cz]
    rfl
  refine ⟨P,?_,?_⟩
  · intro a ha x
    rw [sm a (hull_mono le_top ha)]
    change _ = a * ∑ i ∈ (b.repr x).support, c i (b.repr x i)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [pick_mul hi (b.repr x i).property ha,mul_assoc]
  intro x
  have h (t) := sm (σ (r t)) (in_hull (Subgroup.mem_top _)) x
  simp only [h,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (b.linearCombination_repr x)
  rw [Finsupp.linearCombination_apply,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← mul_assoc,← Finset.sum_mul]
  rw [pick_sum hi r hr (b.repr x i).property]
  rfl

end Parafree.Pro.Average

end

/-!
## An equivariant trace without division by the subgroup index
-/

noncomputable section

namespace Parafree.Pro.Average

universe u v w z b

open Fractions Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {χ : G →* Multiplicative ℤ}
  {p : ℕ} {M : Model G p}
  {V : Type w} [AddCommGroup V] [Module (GroupRing G p) V]
  {W : Type z} [AddCommGroup W] [Module (GroupRing G p) W]

theorem prime_semi (hp : p.Prime) (a : V →+ M.D)
    (h : ∀ g : G, ∀ x, a (unitVec (ZMod p) g • x) = M.act g * a x) :
    ∃ f : V →ₛₗ[M.ρ] M.D, ∀ x, f x = a x := by
  let _ : Module (GroupRing G p) M.D := Module.compHom M.D M.ρ
  have hc (z : ZMod p) (x : V) :
      a (algebraMap (ZMod p) (GroupRing G p) z • x) =
        algebraMap (ZMod p) (GroupRing G p) z • a x := by
    let _ : NeZero p := ⟨hp.ne_zero⟩
    have e : algebraMap (ZMod p) (GroupRing G p) z = z.val := by
      simpa only [ZMod.natCast_zmod_val] using
        map_natCast (algebraMap (ZMod p) (GroupRing G p)) z.val
    rw [e,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,map_nsmul]
  exact ⟨{ toFun := a
           map_add' := map_add a
           map_smul' := check_units a h hc },fun _ => rfl⟩

variable {H : Subgroup G} [H.Normal] [H.FiniteIndex]

theorem average [Fintype (G ⧸ H)] (hp : p.Prime)
    (r : G ⧸ H → G) (hr : ∀ i, QuotientGroup.mk' H (r i) = i)
    (l : V →+ M.D)
    (hl : ∀ h ∈ H, ∀ x, l (unitVec (ZMod p) h • x) = M.act h * l x) :
    ∃ f : V →ₛₗ[M.ρ] M.D, ∀ x,
      f x = ∑ i, M.act (r i)⁻¹ * l (unitVec (ZMod p) (r i) • x) := by
  let a : V →+ M.D := AddMonoidHom.mk'
    (fun x => ∑ i, M.act (r i)⁻¹ * l (unitVec (ZMod p) (r i) • x))
    (fun x y => by simp only [smul_add,map_add,mul_add,Finset.sum_add_distrib])
  apply prime_semi hp a
  intro g x
  let q := QuotientGroup.mk' H
  let e := Equiv.mulRight (q g)
  change ∑ i, M.act (r i)⁻¹ *
      l (unitVec (ZMod p) (r i) • (unitVec (ZMod p) g • x)) =
    M.act g * ∑ i, M.act (r i)⁻¹ * l (unitVec (ZMod p) (r i) • x)
  rw [Finset.mul_sum]
  refine Finset.sum_equiv e (by simp) (fun i _ => ?_)
  let h := r i * g * (r (e i))⁻¹
  have hh : h ∈ H := by
    apply (same_class H _ _).mpr
    rw [map_mul,hr,hr];rfl
  have hc : r i * g = h * r (e i) := (inv_mul_cancel_right _ _).symm
  rw [← mul_smul,← unitVec_mul,hc,unitVec_mul,mul_smul,hl h hh,
    ← mul_assoc,← map_mul,show (r i)⁻¹*h = g*(r (e i))⁻¹ by
      unfold h;rw [mul_assoc,inv_mul_cancel_left],map_mul,mul_assoc]

end Parafree.Pro.Average

end

/-!
## Descent of extensions from a finite-index subgroup
-/

noncomputable section

namespace Parafree.Pro.Average

universe u v w z b

open Fractions Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {χ : G →* Multiplicative ℤ}
  {p : ℕ} {M : Model G p}
  {V : Type w} [AddCommGroup V] [Module (GroupRing G p) V]
  {W : Type z} [AddCommGroup W] [Module (GroupRing G p) W]

variable {H : Subgroup G} [H.Normal] [H.FiniteIndex]

theorem descend (hp : p.Prime) (hi : Independent M.act H)
    (J : Submodule (GroupRing G p) V)
    (h : ∀ g : J →ₛₗ[M.ρ] M.D, ∃ l : Res (ZMod p) H.subtype V →ₛₗ[M.on H] M.D,
      ∀ x : J, l (Res.of _ _ x.val) = g x) : DualOnto M.ρ J := by
  classical
  intro g
  let _ := Fintype.ofFinite (G ⧸ H)
  choose r hr using QuotientGroup.mk'_surjective H
  have hc (z : G) : ∃ t, ∃ h ∈ H, z = h*r t := by
    let i := QuotientGroup.mk' H z
    exact ⟨i,z*(r i)⁻¹,(same_class H _ _).mpr (hr i).symm,(inv_mul_cancel_right _ _).symm⟩
  obtain ⟨P,hP,hQ⟩ := projection hi r hc
  obtain ⟨l,hl⟩ := h g
  let a := Res.of (ZMod p) H.subtype (X := V)
  let L : V →+ M.D := P.comp (l.toAddMonoidHom.comp a.toAddMonoidHom)
  have he (h : G) (hh : h ∈ H) (x : V) :
      L (unitVec (ZMod p) h • x) = M.act h * L x := by
    let y : H := ⟨h,hh⟩
    change P (l (Res.of _ _ (unitVec _ (H.subtype y) • x))) = M.act h * P (l (a x))
    rw [← Res.vec,map_smulₛₗ l,smul_eq_mul,M.on_reg,hP _ (in_hull y.property)]
  obtain ⟨f,hf⟩ := average hp r hr L he
  refine ⟨f,fun x => ?_⟩
  rw [hf]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hQ (g x))
  have hh : L ((unitVec (ZMod p) (r i)) • x.val) =
      P (g ((unitVec (ZMod p) (r i)) • x)) :=
    congrArg P (hl (unitVec (ZMod p) (r i) • x))
  rw [hh,map_smulₛₗ g]
  rfl

theorem descend_ker (hp : p.Prime) (hi : Independent M.act H)
    (f : V →ₗ[GroupRing G p] W)
    (h : DualOnto (M.on H) (Res.map H.subtype f).ker) : DualOnto M.ρ f.ker := by
  refine descend hp hi _ (fun g => ?_)
  let F := Res.map H.subtype f
  let a := Res.of (ZMod p) H.subtype (X := V)
  let u : F.ker →ₛₗ[M.on H] M.D :=
    { toFun := fun x => g ⟨a.symm x.val,x.property⟩
      map_add' := by
        intro x y
        exact map_add g ⟨a.symm x.val,x.property⟩ ⟨a.symm y.val,y.property⟩
      map_smul' := by
        intro r x
        exact map_smulₛₗ g (coeffMap (ZMod p) H.subtype r) ⟨a.symm x.val,x.property⟩ }
  obtain ⟨l,hl⟩ := h u
  exact ⟨l,fun x => hl ⟨a x.val,x.property⟩⟩

end Parafree.Pro.Average

end

/-!
## Dual form of Tor vanishing for the relative module of a derivative closure
-/

noncomputable section

namespace Parafree.Pro.Average

universe u v w z b

open Fractions Relative
open scoped MonoidAlgebra

variable {G : Type u} [Group G] {χ : G →* Multiplicative ℤ}
  {p : ℕ} {M : Model G p}
  {V : Type w} [AddCommGroup V] [Module (GroupRing G p) V]
  {W : Type z} [AddCommGroup W] [Module (GroupRing G p) W]

theorem cover_onto {H : Subgroup G} [H.Normal] [H.FiniteIndex]
    (hp : p.Prime) (hi : Independent M.act H)
    {ψ : H →* Multiplicative ℤ} (hs : Function.Surjective ψ)
    (hk : Independent (M.act.comp H.subtype) ψ.ker)
    (f : V →ₗ[GroupRing G p] W) (hf : Function.Surjective f)
    (hW : Module.Projective (GroupRing ψ.ker p) (Res (ZMod p) (kernelInclusion ψ) W)) :
    DualOnto M.ρ f.ker := by
  let L := restrictModel M H.subtype H.subtype_injective
  have he : Independent L.act ψ.ker := by
    unfold L
    rw [restrict_act]
    exact hk
  let _ : Module.Projective (GroupRing ψ.ker p)
      (Res (ZMod p) (H.subtype.comp ψ.ker.subtype) W) := hW
  have hu : Module.Projective (GroupRing ψ.ker p)
      (Res (ZMod p) ψ.ker.subtype (Res (ZMod p) H.subtype W)) :=
    Module.Projective.of_equiv' (Res.flatten (ZMod p) H.subtype ψ.ker.subtype W).symm
  exact descend_ker hp hi f (Shift.dual_onto (Splitting.choose hs) hp he
    (Res.map _ f) (Res.surj _ hf) hu)

theorem window_onto {T : Tower G} {S : System T M} {m : ℕ} (L : Window S m)
    (f : V →ₗ[GroupRing G p] W) (hf : Function.Surjective f)
    (hW : Module.Projective (GroupRing L.W.char.ker p)
      (Res (ZMod p) (kernelInclusion L.W.char) W)) : DualOnto M.ρ f.ker :=
  cover_onto S.prime (Window.independent (L := L)) (L.W.surjective L.onto)
    (L.axis false).independent f hf hW

theorem closure_onto {α : Type u} {e : G →* P α} [Group.FG G] (h : Compatible e M)
    (H : Subgroup G) (f : V →ₗ[GroupRing G p] Pro.Rel (ZMod p) (dClosure M.act H))
    (hf : Function.Surjective f) : DualOnto M.ρ f.ker := by
  classical
  rcases subsingleton_or_nontrivial G with ht|ht
  · have hz (x : V) : f x = 0 := by
      refine dr_induction (fun z => z = 0) ?_ rfl ?_ ?_ ?_ _
      · intro g
        rw [Subsingleton.elim g 1]
        exact dr_zero _ (Subgroup.one_mem _)
      · intro x y hx hy;rw [hx,hy,zero_add]
      · intro x hx;rw [hx,neg_zero]
      · intro a x hx;rw [hx,smul_zero]
    intro g
    let l := LinearMap.codRestrict f.ker (LinearMap.id : V →ₗ[GroupRing G p] V) hz
    exact ⟨g.comp l,fun _ => rfl⟩
  obtain ⟨T,S,m,L,r,_,hF,_,⟨E⟩,_⟩ := h.local_tree H ∅ (by simp)
  have : Countable G := countable_fg G
  have hi := kernelInclusion_injective L.W.char
  have hr := residual_sub h.injective
  exact window_onto L f hf (E.projective _
    ((noFiniteSubgroups_of_residually_all_primes hr).of_injective _ hi)
    (Almost.on_subgroup (hr 2 Nat.prime_two) hi))

end Parafree.Pro.Average

end
