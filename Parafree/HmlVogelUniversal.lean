module

public import Parafree.HmlVogelTests
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The finite classifying map of each test space under the bouquet
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan Kan.Cells Kan.Bouquet Kan.Edge

variable {X Y W : Shape} {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}

open Classifying CategoryTheory.Limits

variable {α : Type} [Finite α] {f : (rose α).Map X}

theorem Test.genus (h : Test f) : Genus (Fundamental X) (Nat.card α) := by
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  let e := (πrose α).symm.trans (FreeGroup.freeGroupCongr (Fintype.equivFin α))
  have hs := h.acyclic.1.stages
  intro i
  obtain ⟨v⟩ := Acyclic.stage_equiv e i
  exact ⟨(Orr.inverse hs i).trans v⟩

def shrink (X : Shape) : X.Map (nerve (red (Fundamental X))) :=
  classify (reduceGroup (Fundamental X))

theorem shrink_π (X : Shape) :
    πmap (shrink X).loops =
      (πnerve (red (Fundamental X))).toMonoidHom.comp (reduceGroup (Fundamental X)) :=
  πclassify _

theorem shrink_kernel (X : Shape) : (πmap (shrink X).loops).ker = residual (Fundamental X) := by
  rw [shrink_π]
  refine Eq.trans ?_ (QuotientGroup.ker_mk' (residual (Fundamental X)))
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.comp_apply]
  exact map_eq_one_iff (πnerve (red (Fundamental X))).toMonoidHom (πnerve _).injective

theorem normal_surj {f : F →* G} (hf : Function.Surjective f) : NormalBasis f :=
  normal_iff.mpr fun _ _ _ h x => by
    obtain ⟨a,rfl⟩ := hf x
    exact h a

theorem Test.shrink_test (h : Test f) : Test (shrink X) := by
  let _ := h.target.fg
  obtain ⟨hf,_,_,_,hz,_⟩ := theoremE h.genus
  refine ⟨h.target,finite_nerve hf,?_,AcyclicMap.of_graph
    (h.acyclic.graph (graph_rose α)) (graph_nerve hz) ?_⟩
  · rw [shrink_π]
    exact normal_surj ((πnerve _).surjective.comp (QuotientGroup.mk'_surjective _))
  rw [shrink_π]
  apply ab_comp_bijective (ab_bijective _)
  exact ab_of_stages (stages_of_epimorphism (QuotientGroup.mk'_surjective _)
    (QuotientGroup.ker_mk' _).le)

theorem eq_on_π {a b : X.Map Y} (h : a.loops.pi 0 = b.loops.pi 0) :
    πmap a.loops = πmap b.loops := by
  apply MonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := (fundamentalIso X).surjective x
  exact congrArg (fundamentalIso Y) (DFunLike.congr_fun h y)

theorem Test.factors (h : Test f) (hw : LocalOnGroups W) (u : X.Map W) :
    residual (Fundamental X) ≤ (πmap u.loops).ker ∧
    ∀ i, ∀ x : X.Homotopy (i+1), u.loops.pi (i+1) x = 1 := by
  obtain ⟨v,hv⟩ := hw h.shrink_test u
  constructor
  · rw [← eq_on_π (hv 0),Shape.Map.loops_comp,πmap_comp]
    apply (shrink_kernel X).ge.trans
    exact fun x hx => by
      rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one]
  intro i x
  have ht := (classifies_nerve (red (Fundamental X))).2 i
  rw [← hv,Shape.Map.loops_comp,Morph.pi_comp,Subsingleton.elim
    ((shrink X).loops.pi (i+1) x) 1,map_one]

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## Pointed unions and the finite support of homotopy classes
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan Kan.Cells Kan.Bouquet Kan.Edge

variable {X Y W : Shape} {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}

def MonoMap (f : X.Map Y) : Prop := ∀ n, Function.Injective (f.atLevel n)

theorem duplicate_section (x : X.obj n) :
    X.pull (skip 0) (skip_valid _ _) (X.duplicate x) = x := by
  unfold Shape.duplicate
  rw [X.trans]
  exact (X.congr (g := id) (hg := ⟨monotone_id,le_rfl⟩)
    (fun i _ => by simp [dup,skip]) x).trans (X.ident _)

theorem MonoMap.loops {f : X.Map Y} (h : MonoMap f) (n : ℕ) :
    Function.Injective (f.loops.map n) := by
  have hh (x : X.Letters n) : f.atLevel (n+1) x.val ∉ Set.range Y.duplicate := by
    rintro ⟨z,hz⟩
    apply x.property
    refine ⟨X.pull (skip 0) (skip_valid _ _) x.val,h _ ?_⟩
    rw [Shape.duplicate,f.natural,f.natural,← hz,duplicate_section]
  let t (x : X.Letters n) : Y.Letters n := ⟨_,hh x⟩
  have ht : Function.Injective t := fun _ _ he => Subtype.ext (h _ (congrArg Subtype.val he))
  have he : f.loops.map n = FreeGroup.map t := by
    apply FreeGroup.ext_hom
    intro x
    rw [FreeGroup.map.of,← X.letter_of x,Shape.Map.loops_letter]
    exact Y.letter_of (t x)
  rw [he]
  exact FreeGroup.map_injective ht

variable {α : Type}

/-- An increasing family of subcomplexes under the bouquet. The index need
only be directed. All the upper bounds commute with both structure maps. -/
structure Union (a : (rose α).Map W) where
  I : Type
  X : I → Shape
  j (i : I) : (rose α).Map (X i)
  u (i : I) : (X i).Map W
  test (i : I) : Test (j i)
  mono (i : I) : MonoMap (u i)
  base (i : I) : (u i).comp (j i) = a
  cover (n : ℕ) (x : W.obj n) : ∃ i y, (u i).atLevel n y = x
  upper (i j' : I) :
    ∃ (k : I) (s : (X i).Map (X k)) (t : (X j').Map (X k)),
      s.comp (j i) = j k ∧ t.comp (j j') = j k ∧
      (u k).comp s = u i ∧ (u k).comp t = u j'

namespace Union

variable {a : (rose α).Map W} (D : Union a)

theorem initial : Nonempty D.I := by
  obtain ⟨i,_⟩ := D.cover 0 (a.atLevel 0 none)
  exact ⟨i⟩

theorem words (x : W.Loops n) : ∃ i y, (D.u i).loops.map n y = x := by
  induction x using FreeGroup.induction_on with
  | C1 =>
    obtain ⟨i⟩ := D.initial
    exact ⟨i,1,map_one _⟩
  | of x =>
    obtain ⟨i,y,hy⟩ := D.cover (n+1) x.val
    exact ⟨i,(D.X i).letter y,by rw [Shape.Map.loops_letter,hy,W.letter_of]⟩
  | inv_of x hx =>
    obtain ⟨i,y,hy⟩ := hx
    exact ⟨i,y⁻¹,by rw [map_inv,hy]⟩
  | mul x y hx hy =>
    obtain ⟨i,v,hv⟩ := hx
    obtain ⟨j,w,hw⟩ := hy
    obtain ⟨k,s,t,_,_,hs,ht⟩ := D.upper i j
    refine ⟨k,s.loops.map n v * t.loops.map n w,?_⟩
    rw [map_mul]
    change ((D.u k).loops.comp s.loops).map n v *
      ((D.u k).loops.comp t.loops).map n w = _
    rw [← Shape.Map.loops_comp,← Shape.Map.loops_comp,hs,ht,hv,hw]

theorem classes (x : W.Homotopy n) : ∃ i y, (D.u i).loops.pi n y = x := by
  obtain ⟨z,rfl⟩ := cls_surj x
  obtain ⟨i,v,hv⟩ := D.words z.val
  have hz : v ∈ Z (D.X i).Loops n := by
    cases n with
    | zero => exact Subgroup.mem_top _
    | succ n =>
      apply mem_Z.mpr
      intro j hj
      apply (D.mono i).loops n
      rw [Morph.face,hv,map_one]
      exact mem_Z.mp z.property _ hj
  refine ⟨i,cls ⟨v,hz⟩,?_⟩
  rw [Morph.pi_cls]
  exact congrArg cls (Subtype.ext hv)

end Union

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## Universal property for strict local targets
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel.Union

open Kan Kan.Cells Kan.Bouquet Kan.Edge

variable {X Y W : Shape} {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}

variable {α : Type} {a : (rose α).Map W} (D : Union a)

theorem fundamental (x : Fundamental W) : ∃ i y, πmap (D.u i).loops y = x := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (B W.Loops 0) x
  obtain ⟨i,y,h⟩ := D.words v
  exact ⟨i,q y,congrArg q h⟩

include D in
theorem aspherical [Finite α] (hw : LocalOnGroups W) (i : ℕ) :
    Subsingleton (W.Homotopy (i+1)) := by
  have he (z : W.Homotopy (i+1)) : z = 1 := by
    obtain ⟨k,y,rfl⟩ := D.classes z
    exact ((D.test k).factors hw (D.u k)).2 _ _
  exact ⟨fun x y => (he x).trans (he y).symm⟩

theorem compare (p : ∀ i, (D.X i).Map Y)
    (hp : ∀ i j (t : (D.X i).Map (D.X j)), t.comp (D.j i) = D.j j →
      (p j).comp t = p i)
    {i j : D.I} {x : (D.X i).obj n} {y : (D.X j).obj n}
    (h : (D.u i).atLevel n x = (D.u j).atLevel n y) :
    (p i).atLevel n x = (p j).atLevel n y := by
  obtain ⟨k,s,t,hs,ht,hu,hv⟩ := D.upper i j
  have he : s.atLevel n x = t.atLevel n y := by
    apply D.mono k n
    change ((D.u k).comp s).atLevel n x = ((D.u k).comp t).atLevel n y
    rw [hu,hv,h]
  rw [← hp i k s hs,← hp j k t ht]
  exact congrArg ((p k).atLevel n) he

theorem glue (p : ∀ i, (D.X i).Map Y)
    (hp : ∀ i j (t : (D.X i).Map (D.X j)), t.comp (D.j i) = D.j j →
      (p j).comp t = p i) :
    ∃ r : W.Map Y, ∀ i, r.comp (D.u i) = p i := by
  choose i y hy using D.cover
  let f (n : ℕ) (x : W.obj n) := (p (i n x)).atLevel n (y n x)
  have he (n) (k) (z : (D.X k).obj n) :
      f n ((D.u k).atLevel n z) = (p k).atLevel n z :=
    D.compare p hp (hy _ _)
  have hn {m n} {g : ℕ → ℕ} (hg : Valid m n g) (x : W.obj n) :
      f m (W.pull g hg x) = Y.pull g hg (f n x) := by
    obtain ⟨k,z,rfl⟩ := D.cover _ x
    rw [← Shape.Map.natural,he,he,Shape.Map.natural]
  exact ⟨⟨f,hn⟩,fun i => Shape.Map.ext fun n x => he _ i x⟩

include D in
theorem universal (h : StrictLocal Y) (f : (rose α).Map Y) :
    ∃! k : W.Map Y, k.comp a = f := by
  choose p hp hu using fun i => h (D.test i) f
  have he (i j) (t : (D.X i).Map (D.X j)) (ht : t.comp (D.j i) = D.j j) :
      (p j).comp t = p i :=
    hu i _ (show (p j).comp (t.comp (D.j i)) = f by rw [ht,hp])
  obtain ⟨k,hk⟩ := D.glue p he
  obtain ⟨i⟩ := D.initial
  refine ⟨k,?_,?_⟩
  · rw [← D.base i]
    change (k.comp (D.u i)).comp (D.j i) = _
    rw [hk,hp]
  intro z hz
  apply Shape.Map.ext
  intro n x
  obtain ⟨j,y,rfl⟩ := D.cover n x
  have h' : z.comp (D.u j) = p j :=
    hu _ _ (show z.comp ((D.u j).comp (D.j j)) = f by rw [D.base,hz])
  exact congrArg (fun l : (D.X j).Map Y => l.atLevel n y) (h'.trans (hk j).symm)

end Parafree.Pro.Homology.Revised.Vogel.Union

end
