module

public import Parafree.HmlTraceExtension
public import Parafree.Displacement
public import Parafree.HmlDivisionStabilization
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Extension of every crossed homomorphism on a derivative closure
-/

noncomputable section

namespace Parafree.Pro.Derivative

universe u v w

open Fractions Relative Submodule
open scoped MonoidAlgebra

variable {α G : Type u} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G}

theorem factor (M : Model G p) (L : Subgroup G) {d : L → M.D}
    (h : Cross (M.act.comp L.subtype) d) :
    ∃ f : ideal (ZMod p) L →ₛₗ[M.ρ] M.D, ∀ x : L, f (delta (ZMod p) L x) = d x := by
  let _ : Module (GroupRing G p) M.D := Module.compHom M.D M.ρ
  let b : Displacement (ZMod p) L M.D := ⟨d,h⟩
  exact ⟨{ toFun := b.lift
           map_add' := map_add _
           map_smul' := fun r x => map_smul b.lift r x },b.lift_delta⟩

abbrev δ (p : ℕ) (g : G) := delta (ZMod p) ⊤ ⟨g,Subgroup.mem_top _⟩

theorem on_delta (f : ideal (ZMod p) (⊤ : Subgroup G) →ₛₗ[M.ρ] M.D) :
    Cross M.act (fun x => f (δ p x)) := by
  intro x y
  have he : δ p (x*y) = δ p x + unitVec (ZMod p) x • δ p y :=
    delta_mul (ZMod p) ⊤ ⟨x,Subgroup.mem_top _⟩ ⟨y,Subgroup.mem_top _⟩
  dsimp only
  rw [he,map_add,map_smulₛₗ f]
  rfl

theorem closure_extend [Group.FG G] (h : Compatible e M) (H : Subgroup G)
    {d : dClosure M.act H → M.D} (hd : Cross (M.act.comp (dClosure M.act H).subtype) d) :
    ∃ a : G → M.D, Cross M.act a ∧ ∀ x : dClosure M.act H, a x.val = d x := by
  let L := dClosure M.act H
  let b := ontoRel (ZMod p) L ⊤
  have hu : DualOnto M.ρ b.ker := Average.closure_onto h H b (ontoRel_surj _ _ _)
  let r : b.ker →ₗ[GroupRing G p] ideal (ZMod p) L :=
    LinearMap.codRestrict _ ((ideal (ZMod p) ⊤).subtype.comp b.ker.subtype)
      (fun x => (ontoRel_zero x.val).mp x.property)
  obtain ⟨f,hf⟩ := factor M L hd
  obtain ⟨g,hg⟩ := hu (f.comp r)
  refine ⟨_,on_delta g,fun x => ?_⟩
  have h₁ : b (δ p x.val) = 0 := dr_zero _ x.property
  exact (hg ⟨δ p x.val,h₁⟩).trans (hf x)

theorem trivial (hp : p.Prime) (M : Model G p) : dClosure M.act ⊥ = ⊥ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fact p.Prime := ⟨hp⟩
  let d (g : G) := M.act g - 1
  have hd : Cross M.act d := by
    intro x y
    unfold d
    rw [map_mul,mul_sub,mul_one,add_comm,sub_add_sub_cancel]
  apply bot_unique
  intro x hx
  have hz : d x = 0 := hx d hd (by intro y hy;rw [Subgroup.mem_bot.mp hy];unfold d;rw [map_one,sub_self])
  have he : M.ρ (regular G p x) = M.ρ (regular G p 1) :=
    (sub_eq_zero.mp hz).trans (map_one M.act).symm
  exact Subgroup.mem_bot.mpr (MonoidAlgebra.of_injective (M.faithful he))

end Parafree.Pro.Derivative

end

/-!
## The universal derivative space with arbitrary division-vector-space targets
-/

noncomputable section

namespace Parafree.Pro.Derivative

universe u v w

open Fractions Relative Submodule
open scoped MonoidAlgebra

variable {α G : Type u} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G}

abbrev Space (M : Model G p) (L : Subgroup G) :=
  DScalar.Space M.ρ (ideal (ZMod p) L)

def vector (M : Model G p) (L : Subgroup G) (x : L) : Space M L :=
  DScalar.unit M.ρ _ (delta (ZMod p) L x)

def d (M : Model G p) (x : G) : Space M ⊤ :=
  vector M ⊤ ⟨x,Subgroup.mem_top x⟩

theorem product (M : Model G p) (L : Subgroup G) (x y : L) :
    vector M L (x*y) = vector M L x + M.act x.val • vector M L y := by
  rw [vector,delta_mul,map_add,map_smulₛₗ]
  rfl

theorem d_mul (M : Model G p) (x y : G) :
    d M (x*y) = d M x + M.act x • d M y :=
  product M ⊤ ⟨x,Subgroup.mem_top _⟩ ⟨y,Subgroup.mem_top _⟩

variable {V : Type v} [AddCommGroup V] [Module M.D V]

theorem ext {a b : Space M L →ₗ[M.D] V}
    (h : ∀ x, a (vector M L x) = b (vector M L x)) : a = b := by
  apply DScalar.ext
  exact ideal_induction (ZMod p) _ h
    (by rw [map_zero,map_zero,map_zero])
    (fun x y hx hy => by rw [map_add,map_add,map_add,hx,hy])
    (fun r x hx => by rw [map_smulₛₗ,map_smul,map_smul,hx])

theorem universal (c : L → V)
    (hc : ∀ x y, c (x*y) = c x + M.act x.val • c y) :
    ∃! a : Space M L →ₗ[M.D] V, ∀ x, a (vector M L x) = c x := by
  let _ : Module (GroupRing G p) V := Module.compHom V M.ρ
  let b : Displacement (ZMod p) L V := ⟨c,hc⟩
  let f : ideal (ZMod p) L →ₛₗ[M.ρ] V :=
    { toFun := b.lift
      map_add' := map_add _
      map_smul' := fun r x => map_smul b.lift r x }
  have hf (x : L) : DScalar.lift f (vector M L x) = c x :=
    (DScalar.lift_unit f _).trans (b.lift_delta x)
  exact ⟨_,hf,fun a ha => ext (fun x => (ha x).trans (hf x).symm)⟩

theorem spans (M : Model G p) (L : Subgroup G) :
    span M.D (Set.range (vector M L)) = ⊤ := by
  apply top_unique
  intro x _
  by_contra hn
  obtain ⟨a,ha,hne⟩ := functional_not_mem hn
  have he : a = 0 := ext fun t => ha _ (subset_span (Set.mem_range_self t))
  exact hne (by rw [he];rfl)

theorem realize {a : L → M.D} (ha : Cross (M.act.comp L.subtype) a) :
    ∃ b : Space M L →ₗ[M.D] M.D, ∀ x, b (vector M L x) = a x :=
  (universal (M := M) a ha).exists

theorem dual_cross (a : Space M L →ₗ[M.D] M.D) :
    Cross (M.act.comp L.subtype) (fun x => a (vector M L x)) := by
  intro x y
  dsimp only
  rw [product,map_add,map_smul]
  rfl

def incl (M : Model G p) {A L : Subgroup G} (h : A ≤ L) : Space M A →ₗ[M.D] Space M L :=
  DScalar.lift ((DScalar.unit M.ρ _).comp (Submodule.inclusion (ideal_le (ZMod p) h)))

theorem incl_vector (M : Model G p) (h : A ≤ L) (x : A) :
    incl M h (vector M A x) = vector M L (Subgroup.inclusion h x) :=
  DScalar.lift_unit _ _

theorem incl_comp (M : Model G p) (h : A ≤ L) (k : L ≤ H) :
    (incl M k).comp (incl M h) = incl M (h.trans k) := by
  apply ext
  intro x
  rw [LinearMap.comp_apply,incl_vector,incl_vector,incl_vector]
  rfl

end Parafree.Pro.Derivative

end

/-!
## The image of the derivative of a subgroup and the linear description of its closure
-/

noncomputable section

namespace Parafree.Pro.Derivative

universe u v w

open Fractions Relative Submodule
open scoped MonoidAlgebra

variable {α G : Type u} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G}

abbrev toTop (M : Model G p) (L : Subgroup G) : Space M L →ₗ[M.D] Space M ⊤ :=
  incl M le_top

theorem toTop_vector (M : Model G p) {L : Subgroup G} (x : L) :
    toTop M L (vector M L x) = d M x.val := incl_vector M le_top x

def W (M : Model G p) (A : Subgroup G) : Submodule M.D (Space M ⊤) :=
  span M.D (d M '' (A : Set G))

theorem image_eq (M : Model G p) (A : Subgroup G) :
    LinearMap.range (toTop M A) = W M A := by
  rw [LinearMap.range_eq_map,← spans M A,map_span]
  apply congrArg (span M.D)
  ext a
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x.val,x.property,(toTop_vector M x).symm⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨_,Set.mem_range_self (⟨x,hx⟩ : A),toTop_vector M _⟩

theorem closure_iff (M : Model G p) (H : Subgroup G) (x : G) :
    x ∈ dClosure M.act H ↔ d M x ∈ W M H := by
  constructor
  · intro hx
    by_contra hn
    obtain ⟨f,hf,hne⟩ := functional_not_mem hn
    have hc : Cross M.act (fun x => f (d M x)) := by
      intro g h
      dsimp only
      rw [d_mul,map_add,map_smul]
      rfl
    exact hne (hx _ hc (fun g hg => hf _ (subset_span ⟨g,hg,rfl⟩)))
  intro h a ha hv
  obtain ⟨f,hf⟩ := realize (M := M) (L := ⊤) (a := fun g => a g.val)
    (fun s t => ha _ _)
  have he (g : G) : f (d M g) = a g := hf ⟨g,Subgroup.mem_top g⟩
  have hw : W M H ≤ LinearMap.ker f := by
    refine span_le.mpr ?_
    rintro _ ⟨g,hg,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,he]
    exact hv g hg
  rw [← he]
  exact hw h

theorem closure_image (M : Model G p) (H : Subgroup G) :
    LinearMap.range (toTop M (dClosure M.act H)) = W M H := by
  rw [image_eq]
  exact le_antisymm (span_le.mpr (by rintro _ ⟨x,hx,rfl⟩;exact (closure_iff _ _ _).mp hx))
    (span_mono (Set.image_mono (le_closure _ _)))

theorem closure_injective [Group.FG G] (h : Compatible e M) (H : Subgroup G) :
    Function.Injective (toTop M (dClosure M.act H)) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  by_contra hn
  obtain ⟨f,_,hne⟩ := functional_not_mem (D := M.D)
    (show y ∉ (⊥ : Submodule M.D (Space M (dClosure M.act H))) by simpa using hn)
  obtain ⟨a,ha,he⟩ := closure_extend h H (dual_cross f)
  obtain ⟨b,hb⟩ := realize (M := M) (L := ⊤) (a := fun g => a g.val)
    (fun s t => ha _ _)
  have eq : b.comp (toTop M (dClosure M.act H)) = f := by
    refine ext (fun x => ?_)
    rw [LinearMap.comp_apply,toTop_vector]
    exact (hb ⟨x.val,Subgroup.mem_top _⟩).trans (he x)
  exact hne (by rw [← eq,LinearMap.comp_apply,hy,map_zero])

end Parafree.Pro.Derivative

end
