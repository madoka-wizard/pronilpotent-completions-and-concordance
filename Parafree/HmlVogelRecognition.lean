module

public import Parafree.HmlVogelUniversal
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The bouquet in the nerve of an algebraic closure
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan Kan.Cells Kan.Bouquet Kan.Edge

variable {X Y W : Shape} {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}


theorem mono_nerve {k : F →* G} (h : Function.Injective k) : MonoMap (Cells.map k) := by
  intro n x y he
  change Tuple F n at x y
  change bar n (k ∘ x.val) = bar n (k ∘ y.val) at he
  apply tuple_eq
  intro i hi
  apply h
  have ha := congrArg (fun z : Tuple G n => z.val i) he
  simpa only [bar,clip,root,min_eq_left hi,Function.comp_apply,x.property.1,
    y.property.1,map_one,inv_one,one_mul] using ha

variable {α : Type}

def image (j : FreeGroup α →* G) : (rose α).Map (nerve G) :=
  classify (j.comp (πrose α).symm.toMonoidHom)

theorem map_image (j : FreeGroup α →* G) (k : G →* K) :
    (Cells.map k).comp (image j) = image (k.comp j) := by
  apply Shape.Map.ext
  intro n x
  exact map_bar k _

theorem image_test [Finite α] [Group.FG G] {j : FreeGroup α →* G}
    (hn : NormalBasis j) {e : G →* P α} (hi : Function.Injective e)
    (he : ∀ a, e (j a) = unit _ a) : Test (image j) := by
  obtain ⟨hf,_,hz⟩ := corollaryB2 (hn.full.parafree hi he)
  refine ⟨finite_source α,finite_nerve hf,?_,AcyclicMap.of_graph
    (graph_rose α) (graph_nerve hz) ?_⟩
  · rw [image,πclassify]
    exact (normal_pre hn (πrose α).symm.surjective).map (πnerve G).surjective
  rw [image,πclassify]
  exact ab_comp_bijective (ab_bijective _) (ab_comp_bijective
    (ab_of_stages (hn.full.quotients e he)) (ab_bijective _))

theorem Piece.test [Finite α] {j : FreeGroup α →* G} (hj : AlgebraicClosure j)
    {H : Subgroup G} (h : Piece j H) : Test (image (LocalStages.restrict h.contains)) := by
  obtain ⟨⟨p,⟨hp,hi⟩,_⟩,_⟩ := (corollaryE1_groups α .algebraic).2 G j hj
  let _ := (Group.fg_iff_subgroup_fg _).mpr h.fg
  exact image_test h.normal (e := p.comp H.subtype) (hi.comp H.subtype_injective)
    (fun x => DFunLike.congr_fun hp x)

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## A directed union of aspherical finite homotopy types
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan Kan.Cells Kan.Bouquet Kan.Edge

variable {X Y W : Shape} {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}


variable {α : Type} [Finite α] {j : FreeGroup α →* G} 

theorem cover_nerve (h : AlgebraicClosure j) (n : ℕ) (x : Tuple G n) :
    ∃ (H : Subgroup G) (_ : Piece j H) (y : Tuple H n),
      (Cells.map H.subtype).atLevel n y = x := by
  classical
  obtain ⟨H,hH,hh⟩ := covered h ((Finset.range (n+1)).image x.val)
  let v (i : ℕ) : H := if hi : i ≤ n then
    ⟨x.val i,hh _ (Finset.mem_image_of_mem x.val (Finset.mem_range.mpr (by omega)))⟩
    else 1
  refine ⟨H,hH,bar n v,?_⟩
  rw [map_bar]
  apply Eq.trans _ (bar_val x)
  exact bar_eq (fun i hi => by simp [v,hi])

def ascending (h : AlgebraicClosure j) : Union (image j) where
  I := {H : Subgroup G // Piece j H}
  X i := nerve i.val
  j i := image (LocalStages.restrict i.property.contains)
  u i := Cells.map i.val.subtype
  test i := i.property.test h
  mono i := mono_nerve i.val.subtype_injective
  base i := map_image _ _
  cover n x := by
    obtain ⟨H,hH,y,hy⟩ := cover_nerve h n x
    exact ⟨⟨H,hH⟩,y,hy⟩
  upper i k :=
    ⟨⟨i.val ⊔ k.val,i.property.sup k.property⟩,
      Cells.map (Subgroup.inclusion le_sup_left),Cells.map (Subgroup.inclusion le_sup_right),
      map_image _ _,map_image _ _,Cells.map_comp _ _,Cells.map_comp _ _⟩

abbrev Alg (α : Type) := model .algebraic (FreeGroup α)

def entry (α : Type) : (rose α).Map (nerve (Alg α)) :=
  image (canonical .algebraic (FreeGroup α))

def stages (α : Type) [Finite α] : Union (entry α) :=
  ascending (corollaryE1_groups α .algebraic).1

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## Exact kernel at every stage of a localization
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan Kan.Cells Kan.Bouquet Kan.Edge

variable {X Y W : Shape} {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}


variable {α : Type} [Finite α] {j : (rose α).Map X}

theorem Test.kernel (h : Test j) {v : X.Map (nerve (Alg α))}
    (hv : v.comp j = entry α) : (πmap v.loops).ker = residual (Fundamental X) := by
  let c := (πmap j.loops).comp (πrose α).toMonoidHom
  let e := (Alg α).subtype.comp (classifyBack v)
  have he (a) : e (c a) = unit _ a := by
    have hh := congrArg classifyBack hv
    rw [read_comp,entry,image,back_class] at hh
    change (Alg α).subtype (((classifyBack v).comp (πmap j.loops)) (πrose α a)) = _
    rw [hh,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
    rfl
  have hg : Genus (FreeGroup α) (Nat.card α) := by
    let _ := Fintype.ofFinite α
    rw [Nat.card_eq_fintype_card]
    exact Acyclic.stage_equiv (FreeGroup.freeGroupCongr (Fintype.equivFin α))
  have hc : Acyclic.Full c := (normal_pre h.normal (πrose α).surjective).full
  rw [← (inherited_genus hg hc (e := e) he).2]
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← read_class]
  exact (map_eq_one_iff _ (πnerve (Alg α)).injective).trans
    (map_eq_one_iff _ (Alg α).subtype_injective).symm

variable {a : (rose α).Map W}
    {p : W.Map (nerve (Alg α))}

theorem Union.injective (D : Union a) (hw : LocalOnGroups W) (hp : p.comp a = entry α) :
    Function.Injective (πmap p.loops) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨i,y,rfl⟩ := D.fundamental x
  have he : (p.comp (D.u i)).comp (D.j i) = entry α :=
    show p.comp ((D.u i).comp (D.j i)) = _ by rw [D.base,hp]
  apply ((D.test i).factors hw (D.u i)).1
  rwa [← (D.test i).kernel he,Shape.Map.loops_comp,πmap_comp,
    MonoidHom.mem_ker,MonoidHom.comp_apply]

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## Recognition of the Vogel localization by a map of reduced simplicial sets
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan Kan.Cells Kan.Bouquet Kan.Edge

variable {X Y W : Shape} {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}


variable {α : Type} [Finite α] {a : (rose α).Map W}
    {p : W.Map (nerve (Alg α))}

theorem maps_equal {u v : X.Map (nerve G)} (h : u.loops.pi 0 = v.loops.pi 0) : u = v := by
  apply read_injective
  apply MonoidHom.ext
  intro x
  apply (πnerve G).injective
  rw [read_class,read_class,eq_on_π h]

theorem onto (hw : LocalOnGroups W) (hp : p.comp a = entry α) :
    Function.Surjective (πmap p.loops) := by
  let D := stages α
  intro x
  obtain ⟨i,y,rfl⟩ := D.fundamental x
  obtain ⟨v,hv⟩ := hw (D.test i) a
  have he : p.comp v = D.u i := by
    refine (algebraic_local (FreeGroup α) (D.test i) (entry α)).unique ?_ (D.base i)
    change p.comp (v.comp (D.j i)) = entry α
    apply Eq.trans _ hp
    apply maps_equal
    apply MonoidHom.ext
    intro z
    rw [Shape.Map.loops_comp,Morph.pi_comp,hv,Shape.Map.loops_comp,Morph.pi_comp]
  refine ⟨πmap v.loops y,?_⟩
  rw [← he,Shape.Map.loops_comp,πmap_comp,MonoidHom.comp_apply]

theorem pi_zero {v : X.Map Y} (h : Function.Bijective (πmap v.loops)) :
    Function.Bijective (v.loops.pi 0) := by
  let e := (fundamentalIso X).trans ((MulEquiv.ofBijective _ h).trans (fundamentalIso Y).symm)
  have he (x) : v.loops.pi 0 x = e x :=
    ((fundamentalIso Y).symm_apply_apply (v.loops.pi 0 x)).symm
  exact (funext he).symm ▸ e.bijective

theorem Union.recognize (D : Union a) (hw : LocalOnGroups W) (hp : p.comp a = entry α)
    (n : ℕ) : Function.Bijective (p.loops.pi n) := by
  cases n with
  | zero => exact pi_zero ⟨D.injective hw hp,onto hw hp⟩
  | succ i =>
    have := D.aspherical hw i
    have := (classifies_nerve (Alg α)).2 i
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨1,Subsingleton.elim _ _⟩⟩

theorem Union.comparison (D : Union a) (hw : LocalOnGroups W) :
    ∃! p : W.Map (nerve (Alg α)), p.comp a = entry α ∧
      ∀ n : ℕ, Function.Bijective (p.loops.pi n) := by
  obtain ⟨p,hp,hu⟩ := D.universal (algebraic_local (FreeGroup α)) (entry α)
  exact ⟨p,⟨hp,D.recognize hw hp⟩,fun v hv => hu v hv.1⟩

theorem Union.classifies (D : Union a) (hw : LocalOnGroups W) : Classifies (Alg α) W.Loops := by
  obtain ⟨p,⟨_,h⟩,_⟩ := D.comparison hw
  exact ⟨⟨(piBase (Alg α)).trans (MulEquiv.ofBijective _ (h 0)).symm⟩,D.aspherical hw⟩

end Parafree.Pro.Homology.Revised.Vogel

end
