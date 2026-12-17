module

public import Parafree.HmlLemmaThree
public import Parafree.CrossRows
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Derivative bases of arbitrary groups and interpolation of crossed homomorphisms
-/

noncomputable section

namespace Parafree.Pro.Frame

open Fractions Relative Derivative 
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {X S : Set G}

def BasisOn (M : Model G p) (X : Set G) : Prop :=
  ∃ b : Module.Basis X M.D (Space M ⊤), ∀ x : X, b x = d M x.val

theorem basis (M : Model G p) : ∃ X : Set G, BasisOn M X := by
  obtain ⟨ι,f,hf,hs,hi⟩ := exists_linearIndependent' M.D (d M)
  have he : Set.range (d M) = Set.range (vector M ⊤) := by
    exact Set.Subset.antisymm (by rintro _ ⟨x,rfl⟩;exact ⟨⟨x,Subgroup.mem_top _⟩,rfl⟩)
      (by rintro _ ⟨x,rfl⟩;exact ⟨x.val,rfl⟩)
  rw [he,spans] at hs
  let b := Module.Basis.mk hi hs.ge
  let a := Equiv.ofInjective f hf
  refine ⟨Set.range f,b.reindex a,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := a.surjective x
  rw [Module.Basis.reindex_apply,a.symm_apply_apply]
  exact Module.Basis.mk_apply _ _ _

theorem BasisOn.interpolate (b : BasisOn M X) (v : X → M.D) :
    ∃ c : G → M.D, Cross M.act c ∧ ∀ x : X, c x.val = v x := by
  obtain ⟨b,hb⟩ := b
  let f := b.constr ℕ v
  refine ⟨fun g => f (d M g),?_,?_⟩
  · intro x y
    dsimp only
    rw [d_mul,map_add,map_smul,smul_eq_mul]
  intro x
  dsimp only
  rw [← hb]
  exact b.constr_basis _ _ _

def Determines (M : Model G p) (S : Set G) (H : Subgroup G) : Prop :=
  ∀ c : H → M.D, Cross (M.act.comp H.subtype) c →
    (∀ x : H, x.val ∈ S → c x = 0) → ∀ x, c x = 0

end Parafree.Pro.Frame

end

/-!
## Detecting a derivative relation on a finite set of group elements
-/

noncomputable section

namespace Parafree.Pro.Frame

open Fractions Relative Derivative 
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {X S : Set G}

open Finsupp Submodule

def constraints (M : Model G p) (X : Set G) : Set (G →₀ M.D) :=
  Set.range (Fractions.rel M.act) ∪ (fun g : G => single g (1 : M.D)) '' X

theorem BasisOn.row_mem (hb : BasisOn M X) (x : G) :
    single x 1 ∈ span M.D (constraints M X) := by
  by_contra hn
  obtain ⟨L,hL,hne⟩ := functional_not_mem hn
  let c (g : G) := L (single g 1)
  have hc : Cross M.act c := by
    intro g t
    have he := hL _ (subset_span (Or.inl (Set.mem_range_self (g,t))))
    rw [Fractions.rel,map_sub,map_add,map_smul,smul_eq_mul,sub_eq_zero] at he
    exact he.symm
  obtain ⟨f,hf⟩ := realize (M := M) (L := ⊤) (a := fun g => c g.val)
    (fun s t => hc _ _)
  obtain ⟨b,hb⟩ := hb
  have he : f = 0 := by
    apply b.ext
    intro y
    rw [hb]
    exact (hf ⟨y.val,Subgroup.mem_top _⟩).trans (hL _ (subset_span (Or.inr ⟨_,y.property,rfl⟩)))
  exact hne ((hf ⟨x,Subgroup.mem_top _⟩).symm.trans (by rw [he];rfl))

def Holds (M : Model G p) (X E : Set G) (a : G → M.D) : Prop :=
  (∀ g ∈ E, ∀ h ∈ E, a (g*h) = a g + M.act g * a h) ∧
  ∀ g ∈ E, g ∈ X → a g = 0

theorem Holds.mono {E F : Set G} {a : G → M.D} (h : Holds M X E a) (i : F ⊆ E) :
    Holds M X F a :=
  ⟨fun g hg t ht => h.1 g (i hg) t (i ht),fun g hg => h.2 g (i hg)⟩

theorem finite_equations {v : G →₀ M.D} (h : v ∈ span M.D (constraints M X)) :
    ∃ E : Set G, E.Finite ∧ ∀ a : G → M.D, Holds M X E a → linearCombination M.D a v = 0 := by
  classical
  induction h using Submodule.span_induction with
  | mem _ hv =>
    rcases hv with ⟨⟨g,t⟩,rfl⟩|⟨g,hg,rfl⟩
    · refine ⟨{g,t},by simp,fun a ha => ?_⟩
      simp only [Fractions.rel,map_sub,map_add,map_smul,linearCombination_single,one_mul,
        smul_eq_mul,sub_eq_zero]
      exact (ha.1 g (by simp) t (by simp)).symm
    refine ⟨{g},Set.finite_singleton _,fun a ha => ?_⟩
    rw [linearCombination_single,one_smul]
    exact ha.2 _ (by simp) hg
  | zero => exact ⟨∅,Set.finite_empty,fun a _ => map_zero _⟩
  | add v w _ _ ih ik =>
    obtain ⟨E,hE,h⟩ := ih
    obtain ⟨F,hF,k⟩ := ik
    refine ⟨E ∪ F,hE.union hF,fun a ha => ?_⟩
    rw [map_add,h a (ha.mono Set.subset_union_left),k a (ha.mono Set.subset_union_right),add_zero]
  | smul c v _ ih =>
    obtain ⟨E,hE,h⟩ := ih
    exact ⟨E,hE,fun a ha => by rw [map_smul,h a ha,smul_zero]⟩

end Parafree.Pro.Frame

end

/-!
## Testing generation by the kernels of crossed homomorphisms
-/

noncomputable section

namespace Parafree.Pro.Frame

open Fractions Relative Derivative 
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {X S : Set G}

variable {D : Type} [DivisionRing D] {σ : G →* D}

def zeroGroup {c : G → D} (h : Cross σ c) : Subgroup G where
  carrier := {g | c g = 0}
  one_mem' := cross_one h
  mul_mem' {x y} hx hy := (h x y).trans
    (by change c x = 0 at hx; change c y = 0 at hy; rw [hx,hy,mul_zero,add_zero])
  inv_mem' {x} hx := by
    change c x⁻¹ = 0
    simpa only [mul_one] using (cross_zero_iff h x 1).2 (Eq.trans hx (cross_one h).symm)

theorem vanishes_closure {c : G → D} (hc : Cross σ c)
    (h : ∀ x ∈ S, c x = 0) : VanishesOn (Subgroup.closure S) c :=
  fun _ hx => (Subgroup.closure_le (zeroGroup hc)).mpr (fun x hx => h x hx) hx

theorem Determines.mono (h : Determines M S H) (i : S ⊆ X) : Determines M X H :=
  fun c hc h0 => h c hc (fun x hx => h0 x (i hx))

theorem Determines.le {c : L → M.D} (h : Determines M S H) (i : H ≤ L)
    (hc : Cross (M.act.comp L.subtype) c)
    (h0 : ∀ x : L, x.val ∈ H → x.val ∈ S → c x = 0) :
    H ≤ (zeroGroup hc).map L.subtype := by
  intro x hx
  have he := h (fun t => c (Subgroup.inclusion i t)) (fun s t => hc (Subgroup.inclusion i s) (Subgroup.inclusion i t))
    (fun t => h0 (Subgroup.inclusion i t) t.property) ⟨x,hx⟩
  exact ⟨⟨x,i hx⟩,he,rfl⟩

theorem zeroGroup_of_le {c : L → M.D} {hc : Cross (M.act.comp L.subtype) c}
    (i : L ≤ (zeroGroup hc).map L.subtype) (x : L) : c x = 0 := by
  obtain ⟨y,hy,he⟩ := i x.property
  exact (congrArg c (show x = y from (Subtype.ext he).symm)).trans hy

theorem Determines.sup (h : Determines M X H) (k : Determines M X A) :
    Determines M X (H ⊔ A) := by
  intro c hc h0
  exact zeroGroup_of_le (hc := hc) (sup_le (h.le le_sup_left hc (fun x _ => h0 x))
    (k.le le_sup_right hc (fun x _ => h0 x)))

theorem closure (M : Model G p) (S : Set G) : Determines M S (Subgroup.closure S) := by
  intro c hc h0
  apply zeroGroup_of_le (hc := hc)
  apply (Subgroup.closure_le _).mpr
  exact fun x hx => ⟨⟨x,Subgroup.subset_closure hx⟩,h0 _ hx,rfl⟩

theorem fg_map {K : Type} [Group K] (h : H.FG) (f : G →* K) : (H.map f).FG := by
  obtain ⟨S,rfl,hS⟩ := (Subgroup.fg_iff _).mp h
  rw [MonoidHom.map_closure]
  exact (Subgroup.fg_iff _).mpr ⟨_,rfl,hS.image _⟩

end Parafree.Pro.Frame

end

/-!
## Realizing relation (10) in a finitely generated subgroup
-/

noncomputable section

namespace Parafree.Pro.Frame

open Fractions Relative Derivative 
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {X S : Set G}

abbrev localModel (M : Model G p) (L : Subgroup G) :=
  restrictModel M L.subtype L.subtype_injective

abbrev on (L : Subgroup G) (S : Set G) := Subgroup.closure (L.subtype ⁻¹' S)

theorem BasisOn.finite_relation (hb : BasisOn M X) (x : G) :
    ∃ (L : Subgroup G) (S : Set G), L.FG ∧ S.Finite ∧ S ⊆ X ∧ S ⊆ L ∧
      x ∈ (dClosure (localModel M L).act (on L S)).map L.subtype := by
  classical
  obtain ⟨E,hE,h⟩ := finite_equations (hb.row_mem x)
  let L := Subgroup.closure (insert x E)
  have he (y) (hy : y ∈ E) : y ∈ L := Subgroup.subset_closure (Set.mem_insert_of_mem _ hy)
  have hx : x ∈ L := Subgroup.subset_closure (Set.mem_insert _ _)
  let S := X ∩ E
  refine ⟨L,S,(Subgroup.fg_iff _).mpr ⟨_,rfl,hE.insert x⟩,hE.inter_of_right _,
    Set.inter_subset_left,fun y hy => he y hy.2,⟨x,hx⟩,?_,rfl⟩
  rw [localModel,restrict_act]
  intro c hc h0
  let a (g : G) : M.D := if hg : g ∈ L then c ⟨g,hg⟩ else 0
  have ha (g : G) (hg : g ∈ L) : a g = c ⟨g,hg⟩ := dif_pos hg
  have hv : Holds M X E a := by
    constructor
    · intro g hg t ht
      rw [ha g (he _ hg),ha t (he _ ht),ha _ (L.mul_mem (he _ hg) (he _ ht))]
      exact hc ⟨g,he _ hg⟩ ⟨t,he _ ht⟩
    intro g hg hxg
    rw [ha g (he _ hg)]
    exact h0 _ (Subgroup.subset_closure (show (⟨g,he _ hg⟩ : L) ∈ L.subtype ⁻¹' S from ⟨hxg,hg⟩))
  have hz := h a hv
  rw [Finsupp.linearCombination_single,one_smul,ha x hx] at hz
  exact hz

theorem on_subset (L : Subgroup G) (i : S ⊆ L) (M : Model G p) :
    S ⊆ (dClosure (localModel M L).act (on L S)).map L.subtype :=
  fun x hx => ⟨⟨x,i hx⟩,le_closure _ _ (Subgroup.subset_closure
    (show (⟨x,i hx⟩ : L) ∈ L.subtype ⁻¹' S from hx)),rfl⟩

end Parafree.Pro.Frame

end

/-!
## Finitely generated derivative blocks containing individual elements
-/

noncomputable section

namespace Parafree.Pro.Frame

open Fractions Relative Derivative 
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {X S : Set G}

theorem determines_map [Group.FG L] (h : Compatible e M) (S : Set G) :
    Determines M S ((dClosure (localModel M L).act (on L S)).map L.subtype) := by
  let N := localModel M L
  let B := dClosure N.act (on L S)
  let j : B →* B.map L.subtype :=
    (L.subtype.comp B.subtype).codRestrict _ (fun b => ⟨_,b.property,rfl⟩)
  intro c hc h0
  have hd : Cross (N.act.comp B.subtype) (fun b => c (j b)) := by
    have hn : N.act = M.act.comp L.subtype := restrict_act _ _ _
    rw [hn]
    intro a b
    dsimp only
    rw [map_mul]
    exact hc (j a) (j b)
  obtain ⟨a,ha,he⟩ := Derivative.closure_extend
    (h.restrict L.subtype L.subtype_injective) (on L S) hd
  have hz : VanishesOn (on L S) a := by
    apply vanishes_closure ha
    intro x hx
    let y : B := ⟨x,le_closure _ _ (Subgroup.subset_closure hx)⟩
    exact (he y).trans (h0 (j y) hx)
  rintro ⟨x,hx⟩
  obtain ⟨g,hg,rfl⟩ := hx
  exact (he ⟨g,hg⟩).symm.trans (hg a ha hz)

structure Block (M : Model G p) (X : Set G) (B : Subgroup G) (S : Set G) : Prop where
  fg : B.FG
  finite : S.Finite
  basis : S ⊆ X
  sub : S ⊆ B
  generates : Determines M S B

theorem BasisOn.block (hb : BasisOn M X) (h : Compatible e M) (x : G) :
    ∃ B S, Block M X B S ∧ x ∈ B := by
  obtain ⟨L,S,hL,hS,i,j,hx⟩ := hb.finite_relation x
  let _ := (Group.fg_iff_subgroup_fg _).mpr hL
  have hf := (Derivative.lemma32 (h.restrict L.subtype L.subtype_injective) (on L S)).2.1
  exact ⟨_,S,⟨fg_map hf L.subtype,hS,i,on_subset _ j _,determines_map h _⟩,hx⟩

end Parafree.Pro.Frame

end

/-!
## Extending every crossed homomorphism on a subgroup determined by basis elements
-/

noncomputable section

namespace Parafree.Pro.Frame

open Fractions Relative Derivative 
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {X S : Set G}

theorem BasisOn.extend_sub (b : BasisOn M X) (h : Determines M X H)
    {c : H → M.D} (hc : Cross (M.act.comp H.subtype) c) :
    ∃ a : G → M.D, Cross M.act a ∧ ∀ x : H, a x.val = c x := by
  classical
  let v (x : X) := if hx : x.val ∈ H then c ⟨x.val,hx⟩ else 0
  obtain ⟨a,ha,he⟩ := b.interpolate v
  let f (x : H) := a x.val - c x
  have hf : Cross (M.act.comp H.subtype) f := by
    intro x y
    unfold f
    rw [Subgroup.coe_mul,ha,hc,mul_sub]
    change _ - (c x + M.act x.val * c y) = _ + (M.act x.val * a y.val - M.act x.val * c y)
    abel
  have hz (x : H) (hx : x.val ∈ X) : f x = 0 := by
    change a x.val - c x = 0
    exact sub_eq_zero.mpr ((he ⟨x.val,hx⟩).trans (dif_pos x.property))
  exact ⟨a,ha,fun x => sub_eq_zero.mp (h f hf hz x)⟩

theorem BasisOn.extend_local (b : BasisOn M X) (h : Determines M X H)
    (i : H ≤ L) {c : H.subgroupOf L → (localModel M L).D}
    (hc : Cross ((localModel M L).act.comp (H.subgroupOf L).subtype) c) :
    ∃ a : L → (localModel M L).D, Cross (localModel M L).act a ∧
      ∀ x : H.subgroupOf L, a x.val = c x := by
  let j := (Subgroup.subgroupOfEquivOfLe i).symm
  have hn : (localModel M L).act = M.act.comp L.subtype := restrict_act _ _ _
  have hd : Cross (M.act.comp H.subtype) (fun x => c (j x)) := by
    rw [hn] at hc
    intro x y
    dsimp only
    rw [map_mul]
    exact hc (j x) (j y)
  obtain ⟨a,ha,he⟩ := b.extend_sub h hd
  refine ⟨fun x => a x.val,?_,fun x => he (j.symm x)⟩
  rw [hn]
  exact fun x y => ha x.val y.val

theorem injective_of_extension
    (he : ∀ c : H → M.D, Cross (M.act.comp H.subtype) c →
       ∃ a : G → M.D, Cross M.act a ∧ ∀ x : H, a x.val = c x) :
    Function.Injective (toTop M H) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  by_contra hn
  obtain ⟨f,_,hne⟩ := functional_not_mem (D := M.D)
    (show y ∉ (⊥ : Submodule M.D (Space M H)) by simpa using hn)
  obtain ⟨a,ha,he⟩ := he _ (dual_cross f)
  obtain ⟨g,hg⟩ := realize (M := M) (L := ⊤) (a := fun x => a x.val)
    (fun s t => ha _ _)
  have eq : g.comp (toTop M H) = f := by
    refine Derivative.ext (fun x => ?_)
    rw [LinearMap.comp_apply,toTop_vector]
    exact (hg ⟨x.val,Subgroup.mem_top _⟩).trans (he x)
  exact hne (by rw [← eq,LinearMap.comp_apply,hy,map_zero])

end Parafree.Pro.Frame

end

/-!
## The derivative isomorphism for one finite step of the filtration
-/

noncomputable section

namespace Parafree.Pro.Frame

open Fractions Relative Derivative 
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {H A L : Subgroup G} {X S : Set G}

theorem surjective_of_total (h : ∀ c : G → M.D, Cross M.act c →
    VanishesOn H c → ∀ g, c g = 0) : Function.Surjective (toTop M H) := by
  apply LinearMap.range_eq_top.mp
  rw [Derivative.image_eq]
  refine top_unique ?_
  rw [← Derivative.spans M ⊤]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact (closure_iff M H x.val).mp (fun c hc h0 => h c hc h0 _)

theorem Determines.total_join (h : Determines M S A) (i : S ⊆ H)
    {c : (H ⊔ A : Subgroup G) → (localModel M (H ⊔ A)).D}
    (hc : Cross (localModel M (H ⊔ A)).act c)
    (h0 : VanishesOn (H.subgroupOf (H ⊔ A)) c) : ∀ g, c g = 0 := by
  have hn : (localModel M (H ⊔ A)).act = M.act.comp (H ⊔ A : Subgroup G).subtype :=
    restrict_act _ _ _
  rw [hn] at hc
  apply zeroGroup_of_le (hc := hc)
  apply sup_le
  · intro x hx
    let y : (H ⊔ A : Subgroup G) := ⟨x,(show H ≤ H ⊔ A from le_sup_left) hx⟩
    exact ⟨y,h0 y (Subgroup.mem_subgroupOf.mpr hx),rfl⟩
  exact h.le le_sup_right hc (fun x _ hx => h0 x (Subgroup.mem_subgroupOf.mpr (i hx)))

theorem BasisOn.join_iso (b : BasisOn M X) (h : Determines M X H)
    (k : Determines M S A) (i : S ⊆ H) :
    Function.Bijective (toTop (localModel M (H ⊔ A)) (H.subgroupOf (H ⊔ A))) :=
  ⟨injective_of_extension (fun _ hc => b.extend_local h le_sup_left hc),
   surjective_of_total (fun _ hc h0 => k.total_join i hc h0)⟩

theorem fg_inside (h : H.FG) (i : H ≤ L) : (H.subgroupOf L).FG := by
  let _ := (Group.fg_iff_subgroup_fg _).mpr h
  let f := (Subgroup.subgroupOfEquivOfLe i).symm
  exact (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_of_surjective (f := f.toMonoidHom) f.surjective)

end Parafree.Pro.Frame

end
