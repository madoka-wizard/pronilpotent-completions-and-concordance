module

public import Parafree.HmlHowson
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Moving a farthest vertex in the Rips complex
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open Coherence Coherence.Metric
open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {H K : Subgroup G}

theorem ThinTriangles.inward (h : C.ThinTriangles k) (hx : x ≠ 1) :
    ∃ z, C.dist 1 z < C.dist 1 x ∧
      ∀ y, C.dist 1 y ≤ C.dist 1 x → C.dist x y ≤ 4*k+2 → C.dist z y ≤ 4*k+2 := by
  by_cases hs : C.dist 1 x ≤ 2*k+1
  · have hn : C.dist 1 x ≠ 0 := fun e => hx (C.dist_zero e).symm
    exact ⟨1,by simp [Nat.pos_of_ne_zero hn],fun y hy _ => by omega⟩
  obtain ⟨S,hS⟩ := C.shortest x 1
  obtain ⟨z,hz,hz'⟩ := hS.point (show 2*k+1 ≤ C.dist x 1 from by rw [C.symm];omega)
  have he := hS.via hz
  rw [C.symm x 1,C.symm z 1] at he
  refine ⟨z,by omega,?_⟩
  intro y hy hd
  obtain ⟨T,hT⟩ := C.shortest x y
  obtain ⟨U,hU⟩ := C.shortest 1 y
  obtain ⟨p,hp,hp'⟩ := h _ _ _ _ _ _ hS hT hU z hz
  have hh := C.tri z p y
  rcases hp with hp|hp
  · have hr := hT.via hp
    have := C.tri x p z
    rw [C.symm p z] at this
    omega
  have hr := hU.via hp
  have := C.tri 1 p z
  rw [C.symm p z] at this
  omega

/-- A choice of a shorter vertex adjacent to all the relevant neighbours. -/
def ThinTriangles.parent (h : C.ThinTriangles k) (x : G) : G :=
  if hx : x ≠ 1 then (h.inward hx).choose else 1

theorem ThinTriangles.shorter (h : C.ThinTriangles k) (hx : x ≠ 1) :
    C.dist 1 (h.parent x) < C.dist 1 x := by
  rw [parent,dif_pos hx]
  exact (h.inward hx).choose_spec.1

theorem ThinTriangles.shared (h : C.ThinTriangles k) (hx : x ≠ 1)
    (hy : C.dist 1 y ≤ C.dist 1 x) (hd : C.dist x y ≤ 4*k+2) :
    C.dist (h.parent x) y ≤ 4*k+2 := by
  rw [parent,dif_pos hx]
  exact (h.inward hx).choose_spec.2 y hy hd

def ThinTriangles.clamp (h : C.ThinTriangles k) (n : ℕ) (x : G) : G :=
  if C.dist 1 x ≤ n then x else h.clamp n (h.parent x)
termination_by C.dist 1 x
decreasing_by
  apply h.shorter
  intro hx
  subst x
  simp_all

theorem ThinTriangles.fixed (h : C.ThinTriangles k) (hx : C.dist 1 x ≤ n) :
    h.clamp n x = x := by rw [clamp,if_pos hx]

theorem ThinTriangles.recede (h : C.ThinTriangles k) (hx : n < C.dist 1 x) :
    h.clamp n x = h.clamp n (h.parent x) := by rw [clamp,if_neg (not_le.mpr hx)]

end Parafree.Dehn.Cayley

end

/-!
## Contiguous maps contracting the infinite Rips complex
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open Coherence Coherence.Metric
open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {H K : Subgroup G}

theorem ThinTriangles.zero_clamp (h : C.ThinTriangles k) (x : G) : h.clamp 0 x = 1 := by
  by_cases hx : x = 1
  · rw [hx,h.fixed (by simp)]
  have he : 0 < C.dist 1 x :=
    Nat.pos_of_ne_zero (fun e => hx (C.dist_zero e).symm)
  rw [h.recede he,h.zero_clamp (h.parent x)]
termination_by C.dist 1 x
decreasing_by exact h.shorter hx

theorem ThinTriangles.contiguous (h : C.ThinTriangles k) {x y : G} (hn : n ≤ m+1) (hm : m ≤ n+1)
    (hd : C.dist x y ≤ 4*k+2) :
    C.dist (h.clamp n x) (h.clamp m y) ≤ 4*k+2 := by
  by_cases hl : C.dist 1 x ≤ n ∧ C.dist 1 y ≤ m
  · rw [h.fixed hl.1,h.fixed hl.2]
    exact hd
  by_cases he : C.dist 1 y ≤ C.dist 1 x ∧ n < C.dist 1 x
  · have hx : x ≠ 1 := by intro e;rw [e,dist_self] at he;omega
    rw [h.recede he.2]
    exact h.contiguous hn hm (h.shared hx he.1 hd)
  have he' : C.dist 1 x ≤ C.dist 1 y ∧ m < C.dist 1 y := by omega
  have hy : y ≠ 1 := by intro e;rw [e,dist_self] at he';omega
  rw [h.recede he'.2]
  have hw : C.dist x (h.parent y) ≤ 4*k+2 := by
    rw [C.symm]
    exact h.shared hy he'.1 (by rwa [C.symm])
  exact h.contiguous hn hm hw
termination_by C.dist 1 x + C.dist 1 y
decreasing_by
  · exact Nat.add_lt_add_right (h.shorter hx) _
  exact Nat.add_lt_add_left (h.shorter hy) _

/-- All faces lie in finite balls. Their barycentric subdivisions
will give the universal cover of a finite simplicial set. -/
def Faces (C : Cayley G α) (R : ℕ) : Set (Set G) :=
  {S | S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, C.dist x y ≤ R}

theorem face_finite [Finite α] (h : S ∈ C.Faces D) : S.Finite := by
  obtain ⟨x,hx⟩ := h.1
  exact (C.finite_ball x D).subset (fun y hy => h.2 x hx y hy)

theorem face_point (C : Cayley G α) (D : ℕ) (g : G) : {g} ∈ C.Faces D := by
  refine ⟨Set.singleton_nonempty _,?_⟩
  rintro x rfl y rfl
  simp

end Parafree.Dehn.Cayley

end

/-!
## Nerves of finite posets and the simplicial cylinder
-/

noncomputable section

namespace Parafree.Classifying

open CategoryTheory Simplicial
open scoped Simplicial Classical

universe u

variable {X Y : SSet.{u}} {A B : Type u} [PartialOrder A] [PartialOrder B]
    {n : ℕ}

theorem chain_ext {s t : ComposableArrows A n}
    (h : ∀ i, s.obj i = t.obj i) : s = t :=
  ComposableArrows.ext h (fun _ _ => Subsingleton.elim _ _)

theorem finite_nerve (A : Type u) [PartialOrder A] [Finite A] : (nerve A).Finite := by
  let d := Nat.card A
  let _ : (nerve A).HasDimensionLT d := by
    constructor
    intro n hn
    apply top_unique
    intro x _
    by_contra hx
    have hh := (PartialOrder.mem_nerve_nonDegenerate_iff_injective x).mp hx
    have ht := Nat.card_le_card_of_injective _ hh
    rw [Nat.card_fin] at ht
    change n+1 ≤ Nat.card A at ht
    unfold d at hn
    omega
  apply SSet.finite_of_hasDimensionLT _ d
  intro i _
  exact Finite.of_injective
    (fun s : (nerve A).nonDegenerate i => s.val.obj)
    (fun _ _ h => Subtype.ext (chain_ext (congrFun h)))

def endpoint (n : SimplexCategoryᵒᵖ) (i : Fin 2) : (Δ[1] : SSet.{u}).obj n :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ i)

/-- A simplicial homotopy written on the two arguments of the
degreewise product with the actual standard one-simplex. -/
def Elementary (f g : X ⟶ Y) : Prop :=
  ∃ h : ∀ n : SimplexCategoryᵒᵖ, X.obj n → (Δ[1] : SSet.{u}).obj n → Y.obj n,
    (∀ n m (φ : n ⟶ m) x t, Y.map φ (h n x t) = h m (X.map φ x) (Δ[1].map φ t)) ∧
    (∀ n x, h n x (endpoint n 0) = f.app n x) ∧
    ∀ n x, h n x (endpoint n 1) = g.app n x

abbrev Homotopic (f g : X ⟶ Y) : Prop := Relation.EqvGen Elementary f g

def NullOnFinite (X : SSet.{u}) : Prop :=
  ∃ x : X _⦋0⦌, ∀ (K : SSet.{u}) [K.Finite] (f : K ⟶ X), Homotopic f (SSet.const x)

theorem Homotopic.trans {f g h : X ⟶ Y} (p : Homotopic f g) (q : Homotopic g h) :
    Homotopic f h := Relation.EqvGen.trans _ _ _ p q

theorem Homotopic.symm {f g : X ⟶ Y} (p : Homotopic f g) : Homotopic g f := Relation.EqvGen.symm _ _ p

end Parafree.Classifying

end

/-!
## Pointwise inequalities yield homotopies on order complexes
-/

noncomputable section

namespace Parafree.Classifying

open CategoryTheory Simplicial
open scoped Simplicial Classical

universe u

variable {X Y : SSet.{u}} {A B : Type u} [PartialOrder A] [PartialOrder B]
    {n : ℕ}

def interpolate (f g : A →o B) (h : f ≤ g) {n : SimplexCategoryᵒᵖ}
    (x : (nerve A).obj n) (t : (Δ[1] : SSet.{u}).obj n) : (nerve B).obj n :=
  OrderHom.toFunctor
    (show Fin (n.unop.len+1) →o B from
      ⟨fun i => if SSet.stdSimplex.asOrderHom t i = 0 then f (x.obj i) else g (x.obj i),
        by
          intro i j hij
          have ht := (SSet.stdSimplex.asOrderHom t).monotone hij
          have hx := x.monotone hij
          dsimp only
          split <;> split
          · exact f.monotone hx
          · exact (h _).trans (g.monotone hx)
          · rename_i hne he
            exact (hne (le_antisymm (ht.trans he.le) (Fin.zero_le _))).elim
          exact g.monotone hx⟩)

theorem order_homotopy (f g : A →o B) (h : f ≤ g) (p : X ⟶ nerve A) :
    Homotopic (p ≫ nerveMap f.toFunctor) (p ≫ nerveMap g.toFunctor) := by
  apply Relation.EqvGen.rel
  refine ⟨fun n x t => interpolate f g h (p.app n x) t,?_,?_,?_⟩
  · intro n m φ x t
    dsimp only
    rw [p.naturality_apply]
    apply chain_ext
    intro i
    rfl
  · exact fun _ _ => chain_ext (fun _ => rfl)
  exact fun _ _ => chain_ext (fun _ => rfl)

/-- Every vertex of a simplex is obtained by restricting it along the corresponding point. -/
def vertex (n : SimplexCategoryᵒᵖ) (i : Fin (n.unop.len+1)) :
    n ⟶ Opposite.op ⦋0⦌ := (SimplexCategory.const _ _ i).op

theorem at_vertex (p : X ⟶ nerve A) (n : SimplexCategoryᵒᵖ) (x : X.obj n)
    (i : Fin (n.unop.len+1)) :
    (p.app _ (X.map (vertex n i) x)).obj 0 = (p.app n x).obj i := by
  rw [p.naturality_apply]
  rfl

end Parafree.Classifying

end

/-!
## A contraction of the nerve of the face poset on every finite domain
-/

noncomputable section

namespace Parafree.Classifying

open CategoryTheory Simplicial Dehn Dehn.Cayley
open scoped Simplicial Classical

universe u

variable {G α : Type u} [Group G] {C : Cayley G α} {R k n m : ℕ} {a b g : G}

variable (h : C.ThinTriangles k)

def project (h : C.ThinTriangles k) (n : ℕ) :
    C.Faces (4*k+2) →o C.Faces (4*k+2) where
  toFun S := ⟨h.clamp n '' S.val,(S.property.1.image _),by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact h.contiguous (by omega) (by omega) (S.property.2 x hx y hy)⟩
  monotone' := fun _ _ he => Set.image_mono he

def bridge (h : C.ThinTriangles k) (n : ℕ) :
    C.Faces (4*k+2) →o C.Faces (4*k+2) where
  toFun S := ⟨(project h n S).val ∪ (project h (n+1) S).val,by
    refine ⟨(project h n S).property.1.mono Set.subset_union_left,?_⟩
    rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) _ (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩) <;>
      exact h.contiguous (by omega) (by omega) (S.property.2 x hx y hy)⟩
  monotone' := fun _ _ he => Set.union_subset_union (Set.image_mono he) (Set.image_mono he)

def root (C : Cayley G α) (R : ℕ) : (nerve (C.Faces R)) _⦋0⦌ :=
  ComposableArrows.mk₀ ⟨{1},C.face_point R 1⟩

theorem project_zero (S : C.Faces (4*k+2)) :
    project h 0 S = (⟨{1},C.face_point _ _⟩ : C.Faces (4*k+2)) := by
  apply Subtype.ext
  change h.clamp 0 '' S.val = {1}
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact h.zero_clamp _
  obtain ⟨x,hx⟩ := S.property.1
  exact fun hy => ⟨x,hx,(h.zero_clamp x).trans (show y = 1 from hy).symm⟩

theorem project_null {X : SSet.{u}} (p : X ⟶ nerve (C.Faces (4*k+2))) (n : ℕ) :
    Homotopic (p ≫ nerveMap (project h n).toFunctor) (SSet.const (root C _)) := by
  induction n with
  | zero =>
    have he : p ≫ nerveMap (project h 0).toFunctor = SSet.const (X := X) (root C _) := by
      apply NatTrans.ext
      funext i
      apply ConcreteCategory.hom_ext
      intro x
      exact chain_ext (fun _ => project_zero h _)
    rw [he]
    exact .refl _
  | succ n ih =>
    have h₀ : project h n ≤ bridge h n := fun _ => Set.subset_union_left
    have h₁ : project h (n+1) ≤ bridge h n := fun _ => Set.subset_union_right
    exact Homotopic.trans (order_homotopy _ _ h₁ p)
      (Homotopic.trans (Homotopic.symm (order_homotopy _ _ h₀ p)) ih)

end Parafree.Classifying

end

/-!
## Finiteness on vertices suffices for contraction
-/

noncomputable section

namespace Parafree.Classifying

open CategoryTheory Simplicial Dehn Dehn.Cayley
open scoped Simplicial Classical

universe u

variable {G α : Type u} [Group G] {C : Cayley G α} {R k n m : ℕ} {a b g : G}

theorem project_fixed (h : C.ThinTriangles k) (s : C.Faces (4*k+2))
    (hs : ∀ x ∈ s.val, C.dist 1 x ≤ n) : project h n s = s := by
  apply Subtype.ext
  change h.clamp n '' s.val = s.val
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [h.fixed (hs _ hy)]
  exact fun hx => ⟨x,hx,h.fixed (hs _ hx)⟩

theorem finite_null [Finite α] (h : C.ThinTriangles k) :
    NullOnFinite (nerve (C.Faces (4*k+2))) := by
  refine ⟨root _ _,?_⟩
  intro X hf p
  let s (x : X _⦋0⦌) := (p.app _ x).obj 0
  have hh : (⋃ x, (s x).val).Finite :=
    Set.finite_iUnion (fun x => face_finite (s x).property)
  obtain ⟨n,hn⟩ := (hh.image (C.dist 1)).bddAbove
  have he : p ≫ nerveMap (project h n).toFunctor = p := by
    apply NatTrans.ext
    funext j
    apply ConcreteCategory.hom_ext
    intro x
    apply chain_ext
    intro i
    change project h n ((p.app j x).obj i) = _
    apply project_fixed
    intro y hy
    rw [← at_vertex p j x i] at hy
    exact hn ⟨y,Set.mem_iUnion.mpr ⟨X.map (vertex j i) x,hy⟩,rfl⟩
  have ht := project_null h p n
  rwa [he] at ht

def translate (C : Cayley G α) (R : ℕ) (g : G) : C.Faces R →o C.Faces R where
  toFun S := ⟨(g * ·) '' S.val,(S.property.1.image _),by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [C.dist_left]
    exact S.property.2 x hx y hy⟩
  monotone' := fun _ _ he => Set.image_mono he

theorem translate_one (s : C.Faces R) : translate C R 1 s = s := by
  apply Subtype.ext
  change (1 * ·) '' s.val = _
  simp

theorem translate_mul (s : C.Faces R) (a b : G) :
    translate C R (a*b) s = translate C R a (translate C R b s) := by
  apply Subtype.ext
  change ((a*b) * ·) '' s.val = (a * ·) '' ((b * ·) '' s.val)
  simp only [Set.image_image,mul_assoc]

end Parafree.Classifying

end

/-!
## A torsion-free group acts freely even on unordered finite faces
-/

noncomputable section

namespace Parafree.Classifying

open CategoryTheory Simplicial Dehn Dehn.Cayley
open scoped Simplicial Classical

universe u

variable {G α : Type u} [Group G] {C : Cayley G α} {R k n m : ℕ} {a b g : G}

def NoTorsion (G : Type u) [Group G] := ∀ g : G, ∀ n : ℕ, 0 < n → g^n = 1 → g = 1

theorem translate_free [Finite α] (ht : NoTorsion G)
    (s : C.Faces R) (he : translate C R g s = s) : g = 1 := by
  obtain ⟨x,hx⟩ := s.property.1
  let _ := (face_finite s.property).to_subtype
  have hh (n : ℕ) : g^n*x ∈ s.val := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have hm : g*(g^n*x) ∈ (translate C R g s).val := ⟨_,ih,rfl⟩
      rwa [he,← mul_assoc,← pow_succ'] at hm
  obtain ⟨m,n,hmn,heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n => (⟨g^n*x,hh n⟩ : s.val))
  have hr : g^m = g^n := mul_right_cancel (congrArg Subtype.val heq)
  have hc {i j : ℕ} (hi : i < j) (hij : g^i = g^j) : g = 1 := by
    apply ht g (j-i) (by omega)
    apply mul_right_cancel (b := g^i)
    rw [← pow_add,Nat.sub_add_cancel hi.le,one_mul,hij]
  exact (lt_or_gt_of_ne hmn).elim (fun h => hc h hr) (fun h => hc h hr.symm)

def shift (C : Cayley G α) (R : ℕ) (g : G) : nerve (C.Faces R) ⟶ nerve (C.Faces R) :=
  nerveMap (translate C R g).toFunctor

theorem shift_one {i : SimplexCategoryᵒᵖ} (x : (nerve (C.Faces R)).obj i) :
    (shift C R 1).app i x = x :=
  chain_ext (fun _ => translate_one _)

theorem shift_mul {i : SimplexCategoryᵒᵖ} (x : (nerve (C.Faces R)).obj i) (a b : G) :
    (shift C R (a*b)).app i x = (shift C R a).app i ((shift C R b).app i x) :=
  chain_ext (fun _ => translate_mul _ _ _)

theorem shift_injective [Finite α] (ht : NoTorsion G) {i : SimplexCategoryᵒᵖ}
    (x : (nerve (C.Faces R)).obj i) :
    Function.Injective (fun g : G => (shift C R g).app i x) := by
  intro a b he
  have he' : (shift C R (b⁻¹*a)).app i x = x := by
    rw [shift_mul,show (shift C R a).app i x = _ from he,← shift_mul,inv_mul_cancel,shift_one]
  have hw : translate C R (b⁻¹*a) (x.obj 0) = x.obj 0 :=
    congrArg (fun y : (nerve (C.Faces R)).obj i => y.obj 0) he'
  exact (inv_mul_eq_one.mp (translate_free ht _ hw)).symm

end Parafree.Classifying

end

/-!
## Simplicial principal G-covers with simplex lifting
-/

noncomputable section

namespace Parafree.Classifying

open CategoryTheory Simplicial
open scoped Simplicial Classical

universe u

variable {X Y : SSet.{u}} {A B : Type u} [PartialOrder A] [PartialOrder B]
    {n : ℕ}

variable {G : Type u} [Group G]

structure Action (G : Type u) [Group G] (X : SSet.{u}) where
  act : G → (X ⟶ X)
  one : ∀ i (x : X.obj i), (act 1).app i x = x
  mul : ∀ g h i (x : X.obj i), (act (g*h)).app i x = (act g).app i ((act h).app i x)

namespace Action

variable (A : Action G X)

def orbit (i : SimplexCategoryᵒᵖ) : Setoid (X.obj i) where
  r x y := ∃ g, (A.act g).app i x = y
  iseqv := by
    refine ⟨fun x => ⟨1,A.one _ x⟩,?_,?_⟩
    · rintro x _ ⟨g,rfl⟩
      exact ⟨g⁻¹,by rw [← A.mul,inv_mul_cancel,A.one]⟩
    rintro x _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨h*g,A.mul _ _ _ _⟩

def base : SSet.{u} where
  obj i := Quotient (A.orbit i)
  map {i j} f := ↾(Quotient.map (X.map f) (by
    rintro x _ ⟨g,rfl⟩
    exact ⟨g,(A.act g).naturality_apply f x⟩))
  map_id i := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn with
    | _ y =>
      change Quotient.mk _ (X.map (𝟙 i) y) = Quotient.mk _ y
      rw [X.map_id]
      rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn with
    | _ y =>
      change Quotient.mk _ (X.map (f ≫ g) y) = Quotient.mk _ (X.map g (X.map f y))
      rw [X.map_comp]
      rfl

def quotient : X ⟶ A.base where
  app i := ↾(Quotient.mk (A.orbit i))
  naturality _ _ _ := rfl

theorem onto (i : SimplexCategoryᵒᵖ) : Function.Surjective (A.quotient.app i) :=
  Quotient.mk_surjective

theorem fibre {i : SimplexCategoryᵒᵖ} (x y : X.obj i) :
    A.quotient.app i x = A.quotient.app i y ↔ ∃ g, (A.act g).app i x = y :=
  Quotient.eq

def Free : Prop :=
  ∀ i (x : X.obj i), Function.Injective fun g => (A.act g).app i x

/-- Each simplex lifts uniquely after choosing the lift of any vertex.
In fact the same holds for any restriction operator. -/
theorem lift (hf : A.Free) {i j : SimplexCategoryᵒᵖ} (u : i ⟶ j)
    (b : A.base.obj i) (x : X.obj j) (he : A.base.map u b = A.quotient.app j x) :
    ∃! y : X.obj i, A.quotient.app i y = b ∧ X.map u y = x := by
  obtain ⟨z,rfl⟩ := A.onto i b
  rw [← A.quotient.naturality_apply] at he
  obtain ⟨g,rfl⟩ := (A.fibre _ _).mp he
  refine ⟨(A.act g).app i z,⟨((A.fibre _ _).mpr ⟨g,rfl⟩).symm,
    ((A.act g).naturality_apply u z).symm⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  obtain ⟨h,rfl⟩ := (A.fibre _ _).mp hy.symm
  have hh : h = g := hf _ _ (((A.act h).naturality_apply u z).trans hy')
  rw [hh]

end Action

end Parafree.Classifying

end

/-!
## The quotient Rips complex has finitely many nondegenerate simplices
-/

noncomputable section

namespace Parafree.Classifying

open CategoryTheory Simplicial Dehn Dehn.Cayley
open scoped Simplicial Classical

universe u

variable {G α : Type u} [Group G] {C : Cayley G α} {R k n m : ℕ} {a b g : G}

def translations (C : Cayley G α) (R : ℕ) : Action G (nerve (C.Faces R)) where
  act := shift C R
  one _ x := shift_one x
  mul a b _ x := shift_mul x a b

def localFaces (C : Cayley G α) (R : ℕ) : Set (C.Faces R) :=
  {S | S.val ⊆ {y | C.dist 1 y ≤ R}}

theorem finite_local [Finite α] (C : Cayley G α) (R : ℕ) : Finite (localFaces C R) := by
  let B := {y | C.dist 1 y ≤ R}
  let _ := (C.finite_ball 1 R).powerset.to_subtype
  let i : localFaces C R → ↥(𝒫 B) := fun s => ⟨s.val.val,s.property⟩
  exact Finite.of_injective i (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : ↥(𝒫 B) => z.val) h)))

def localInclusion (C : Cayley G α) (R : ℕ) : localFaces C R →o C.Faces R :=
  ⟨Subtype.val, fun _ _ h => h⟩

def localMap (C : Cayley G α) (R : ℕ) :
    nerve (localFaces C R) ⟶ (translations C R).base :=
  nerveMap (localInclusion C R).toFunctor ≫ (translations C R).quotient

theorem local_surjective (C : Cayley G α) (R : ℕ) (i : SimplexCategoryᵒᵖ) :
    Function.Surjective ((localMap C R).app i) := by
  intro b
  let A := translations C R
  obtain ⟨x,rfl⟩ := A.onto i b
  obtain ⟨g,hg⟩ := (x.obj 0).property.1
  let y := (A.act g⁻¹).app i x
  have hh (j : Fin (i.unop.len+1)) : y.obj j ∈ localFaces C R := by
    have hj : g ∈ (x.obj j).val := x.monotone (Fin.zero_le j) hg
    rintro z ⟨v,hv,rfl⟩
    change C.dist 1 (g⁻¹*v) ≤ R
    rw [C.dist_diff]
    exact (x.obj j).property.2 g hj v hv
  let s : Fin (i.unop.len+1) →o localFaces C R :=
    ⟨fun j => ⟨y.obj j,hh j⟩,fun _ _ he => y.monotone he⟩
  refine ⟨s.toFunctor,?_⟩
  apply Eq.symm
  apply (A.fibre _ _).mpr
  exact ⟨g⁻¹,chain_ext (fun _ => rfl)⟩

theorem finite_base [Finite α] (C : Cayley G α) (R : ℕ) : (translations C R).base.Finite := by
  let _ := finite_local C R
  let _ := finite_nerve (localFaces C R)
  let _ (i : SimplexCategoryᵒᵖ) : Epi ((localMap C R).app i) :=
    (CategoryTheory.epi_iff_surjective _).mpr (local_surjective C R i)
  let _ := NatTrans.epi_of_epi_app (localMap C R)
  exact SSet.finite_of_epi (localMap C R)

end Parafree.Classifying

end

/-!
## Finite classifying spaces in the simplicial covering model
-/

noncomputable section

namespace Parafree.Classifying

open CategoryTheory Simplicial Dehn Dehn.Cayley
open scoped Simplicial Classical

universe u

variable {G α : Type u} [Group G] {C : Cayley G α} {R k n m : ℕ} {a b g : G}

/-- A contraction in successive simplicial homotopies, stationary at
the identity on every given finite subcomplex from some point on.
The same is required after pullback along any finite test map. -/
def Exhaustion (E : SSet.{u}) : Prop :=
  ∃ (o : E _⦋0⦌) (p : ℕ → (E ⟶ E)), p 0 = SSet.const o ∧
    (∀ n, ∃ q, Elementary (p n) q ∧ Elementary (p (n+1)) q) ∧
    ∀ (X : SSet.{u}) [X.Finite] (f : X ⟶ E), ∃ N, ∀ n ≥ N, f ≫ p n = f

theorem exhaustion [Finite α] (h : C.ThinTriangles k) :
    Exhaustion (nerve (C.Faces (4*k+2))) := by
  let E := nerve (C.Faces (4*k+2))
  refine ⟨root _ _,fun n => nerveMap (project h n).toFunctor,?_,?_,?_⟩
  · apply NatTrans.ext
    funext j
    apply ConcreteCategory.hom_ext
    intro x
    exact chain_ext (fun _ => project_zero h _)
  · intro i
    have hh (f g : C.Faces (4*k+2) →o C.Faces (4*k+2)) (he : f ≤ g) :
        Elementary (nerveMap f.toFunctor) (nerveMap g.toFunctor) := by
      refine ⟨fun _ x t => interpolate f g he x t,fun _ _ _ _ _ => chain_ext (fun _ => rfl),
        fun _ _ => chain_ext (fun _ => rfl),fun _ _ => chain_ext (fun _ => rfl)⟩
    exact ⟨nerveMap (bridge h i).toFunctor,hh _ _ (fun _ => Set.subset_union_left),
      hh _ _ (fun _ => Set.subset_union_right)⟩
  intro X hf f
  let s (x : X _⦋0⦌) := (f.app _ x).obj 0
  have hh : (⋃ x, (s x).val).Finite :=
    Set.finite_iUnion (fun x => face_finite (s x).property)
  obtain ⟨N,hN⟩ := (hh.image (C.dist 1)).bddAbove
  refine ⟨N,?_⟩
  intro n hn
  apply NatTrans.ext
  funext j
  apply ConcreteCategory.hom_ext
  intro x
  apply chain_ext
  intro i
  change project h n ((f.app j x).obj i) = _
  apply project_fixed
  intro y hy
  rw [← at_vertex f j x i] at hy
  exact le_trans (hN ⟨y,Set.mem_iUnion.mpr ⟨X.map (vertex j i) x,hy⟩,rfl⟩) hn

/-- A finite simplicial quotient of an explicitly contracting simplicial
set by a free action. Any restriction of any simplex lifts uniquely as
soon as its restriction below is fixed, including a single vertex. -/
def FiniteModel (G : Type u) [Group G] : Prop :=
  ∃ (E : SSet.{u}) (A : Action G E), A.Free ∧ A.base.Finite ∧
    Exhaustion E ∧ NullOnFinite E ∧
    ∀ (i j : SimplexCategoryᵒᵖ) (f : i ⟶ j) (b : A.base.obj i) (x : E.obj j),
      A.base.map f b = A.quotient.app j x →
      ∃! y : E.obj i, A.quotient.app i y = b ∧ E.map f y = x

theorem rips (h : HasThinTriangles G) (ht : NoTorsion G) : FiniteModel G := by
  obtain ⟨α,hα,C,k,hs⟩ := h
  let A := translations C (4*k+2)
  have hf : A.Free := fun _ x => shift_injective ht x
  exact ⟨_,A,hf,finite_base _ _,exhaustion hs,finite_null hs,fun _ _ f => A.lift hf f⟩

end Parafree.Classifying

end
