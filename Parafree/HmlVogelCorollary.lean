module

public import Parafree.HmlVogelInvariant
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Locality with respect to the actual homotopy relation on simplicial groups
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan Kan.Cells Kan.Bouquet Kan.Edge

variable {X Y W : Shape} {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}


open _root_.Simplicial CategoryTheory

def Related (u v : Morph X.Loops Y.Loops) : Prop :=
  Nonempty (SimplicialObject.Homotopy u.asNat v.asNat)

theorem Related.pi {u v : Morph X.Loops Y.Loops} (h : Related u v) (i : ℕ) :
    u.pi i = v.pi i := Compare.invariant h.some i

theorem Related.base {u v : Morph X.Loops Y.Loops} (h : Related u v) :
    πmap u = πmap v := by
  apply MonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := (fundamentalIso X).surjective x
  exact congrArg (fundamentalIso Y) (DFunLike.congr_fun (h.pi 0) y)

/-- Every pointed map of loop groups extends up to simplicial homotopy. -/
def Local (W : Shape) : Prop :=
  ∀ {X Y : Shape} {f : X.Map Y}, Test f → ∀ u : Morph X.Loops W.Loops,
    ∃ v : Morph Y.Loops W.Loops, Related (v.comp f.loops) u

def UniqueLocal (W : Shape) : Prop :=
  ∀ {X Y : Shape} {f : X.Map Y}, Test f → ∀ v w : Morph Y.Loops W.Loops,
    Related (v.comp f.loops) (w.comp f.loops) → Related v w

def classMap (u : Morph X.Loops (nerve G).Loops) : X.Map (nerve G) :=
  classify ((πnerve G).symm.toMonoidHom.comp (πmap u))

theorem classMap_π (u : Morph X.Loops (nerve G).Loops) :
    πmap (classMap u).loops = πmap u := by
  rw [classMap,πclassify]
  exact MonoidHom.ext fun x => (πnerve G).apply_symm_apply _

theorem equal_maps {x y : X.Map (nerve G)} (h : πmap x.loops = πmap y.loops) : x = y := by
  apply read_injective
  exact MonoidHom.ext fun i => (πnerve G).injective (by rw [read_class,read_class,h])

theorem localized (h : StrictLocal (nerve G)) : Local (nerve G) := by
  intro A B f hf u
  obtain ⟨v,hv,_⟩ := h hf (classMap u)
  refine ⟨v.loops,Compare.homotopic _ _ ?_ (classifies_nerve G).2⟩
  rw [← Shape.Map.loops_comp,hv,classMap_π]

theorem cancel (h : StrictLocal (nerve G)) {f : X.Map Y} (hf : Test f)
    {v w : Morph Y.Loops (nerve G).Loops}
    (he : (πmap v).comp (πmap f.loops) = (πmap w).comp (πmap f.loops)) : πmap v = πmap w := by
  have ha : (classMap v).comp f = (classMap w).comp f := by
    apply equal_maps
    rw [Shape.Map.loops_comp,Shape.Map.loops_comp,πmap_comp,πmap_comp,classMap_π,classMap_π,he]
  have hb : classMap v = classMap w := (h hf _).unique ha rfl
  rw [← classMap_π v,hb,classMap_π]

theorem uniquely_local (h : StrictLocal (nerve G)) : UniqueLocal (nerve G) := by
  intro A B f hf v w hv
  refine Compare.homotopic _ _ (cancel h hf ?_) (classifies_nerve G).2
  rw [← πmap_comp,← πmap_comp,hv.base]

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## The comparison for arbitrary local models with an exhaustion under the rose
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan Kan.Cells Kan.Bouquet Kan.Edge

variable {X Y W : Shape} {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}


variable {α : Type} [Finite α] {a : (rose α).Map W}
    {p : W.Map (nerve (Alg α))}

theorem Test.vanish {j : (rose α).Map X} (h : Test j) (hw : Local W)
    (u : Morph X.Loops W.Loops) :
    residual (Fundamental X) ≤ (πmap u).ker ∧
    ∀ i, ∀ x : X.Homotopy (i+1), u.pi (i+1) x = 1 := by
  obtain ⟨v,hv⟩ := hw h.shrink_test u
  constructor
  · rw [← hv.base,πmap_comp]
    apply (shrink_kernel X).ge.trans
    exact fun x hx => by
      rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one]
  intro i x
  have ht := (classifies_nerve (red (Fundamental X))).2 i
  rw [← hv.pi,Morph.pi_comp,Subsingleton.elim ((shrink X).loops.pi (i+1) x) 1,map_one]

theorem local_surj (hw : Local W) (hp : p.comp a = entry α) :
    Function.Surjective (πmap p.loops) := by
  let D := stages α
  intro x
  obtain ⟨i,y,rfl⟩ := D.fundamental x
  obtain ⟨v,hv⟩ := hw (D.test i) a.loops
  have he : πmap (p.loops.comp v) = πmap (D.u i).loops := by
    apply cancel (algebraic_local _) (D.test i)
    rw [πmap_comp,MonoidHom.comp_assoc,← πmap_comp,hv.base,← πmap_comp,
      ← Shape.Map.loops_comp,hp,← πmap_comp,← Shape.Map.loops_comp,D.base]
  rw [πmap_comp] at he
  exact ⟨πmap v y,DFunLike.congr_fun he y⟩

theorem Union.local_inj (D : Union a) (hw : Local W) (hp : p.comp a = entry α) :
    Function.Injective (πmap p.loops) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨i,y,rfl⟩ := D.fundamental x
  have he : (p.comp (D.u i)).comp (D.j i) = entry α :=
    show p.comp ((D.u i).comp (D.j i)) = _ by rw [D.base,hp]
  apply ((D.test i).vanish hw (D.u i).loops).1
  rwa [← (D.test i).kernel he,Shape.Map.loops_comp,πmap_comp,
    MonoidHom.mem_ker,MonoidHom.comp_apply]

theorem Union.high (D : Union a) (hw : Local W) (i : ℕ) :
    Subsingleton (W.Homotopy (i+1)) := by
  have he (z : W.Homotopy (i+1)) : z = 1 := by
    obtain ⟨k,y,rfl⟩ := D.classes z
    exact ((D.test k).vanish hw (D.u k).loops).2 _ _
  exact ⟨fun x y => (he x).trans (he y).symm⟩

omit [Finite α] in
theorem Union.reduced (D : Union a) : W.Reduced := by
  refine ⟨⟨a.atLevel 0 none⟩,⟨fun x y => ?_⟩⟩
  obtain ⟨i,u,rfl⟩ := D.cover _ x
  obtain ⟨j,v,rfl⟩ := D.cover _ y
  obtain ⟨k,s,t,_,_,hs,ht⟩ := D.upper i j
  have := (D.test k).target.1.2
  rw [← hs,← ht]
  exact congrArg ((D.u k).atLevel 0) (Subsingleton.elim _ _)

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## Corollary E.1, the homotopy equivalence including both inverse homotopies
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan Kan.Cells Kan.Bouquet Kan.Edge

variable {X Y W : Shape} {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}


open CategoryTheory.Limits

variable {α : Type}

/-- The two properties of a Vogel localization used in §6. The exhaustion
is by tests of finite homotopy type. There is no assumption on the answer
for the fundamental or higher homotopy groups. -/
structure Localization (a : (rose α).Map W) : Prop where
  local_maps : Local W
  exhaustion : Nonempty (Union a)

theorem explicit_model (α : Type) [Finite α] :
    Localization (entry α) ∧ UniqueLocal (nerve (Alg α)) ∧
      ∀ Y : Shape, StrictLocal Y → ∀ u : (rose α).Map Y,
        ∃! v : (nerve (Alg α)).Map Y, v.comp (entry α) = u :=
  ⟨⟨localized (algebraic_local _),⟨stages α⟩⟩,uniquely_local (algebraic_local _),
    fun _ => (stages α).universal⟩

theorem Localization.equivalence [Finite α] {a : (rose α).Map W} (h : Localization a) :
    W.Reduced ∧ Classifies (Alg α) W.Loops ∧
    ∃! p : W.Map (nerve (Alg α)), p.comp a = entry α ∧ Compare.Equivalence p.loops ∧
      ∀ n : ℕ, Function.Bijective (p.loops.pi n) := by
  obtain ⟨D⟩ := h.exhaustion
  obtain ⟨p,hp,hu⟩ := D.universal (algebraic_local (FreeGroup α)) (entry α)
  have he : Function.Bijective (πmap p.loops) :=
    ⟨D.local_inj h.local_maps hp,local_surj h.local_maps hp⟩
  have hw := D.high h.local_maps
  have ht := (classifies_nerve (Alg α)).2
  have hz := pi_zero he
  refine ⟨D.reduced,⟨⟨(piBase _).trans (MulEquiv.ofBijective _ hz).symm⟩,hw⟩,
    p,⟨hp,Compare.equivalence he hw ht,?_⟩,fun v hv => hu v hv.1⟩
  rintro (_|n)
  · exact hz
  have := hw n
  have := ht n
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨1,Subsingleton.elim _ _⟩⟩

/-- The comparison applies to every model with the two localization
properties. The displayed entry realizes such a model. -/
theorem corollaryE1 (α : Type) [Finite α] :
    Localization (entry α) ∧
    (∀ {W : Shape} {a : (rose α).Map W}, Localization a →
      Classifies (Alg α) W.Loops ∧ ∃ p : W.Map (nerve (Alg α)),
        p.comp a = entry α ∧ Compare.Equivalence p.loops) ∧
    ∀ t : Theory, Universal t (canonical t (FreeGroup α)) ∧
      ∀ (B : Type) [Group B] (j : FreeGroup α →* B), Universal t j →
        (∃! e : B →* P α, e.comp j = unit _ ∧ Function.Injective e) ∧
        ∀ n : ℕ, 2 ≤ n → IsZero (groupHomology (Orr.trivial B) n) := by
  refine ⟨(explicit_model α).1,?_,corollaryE1_groups α⟩
  intro W a h
  obtain ⟨_,hc,p,⟨hp,he,_⟩,_⟩ := h.equivalence
  exact ⟨hc,p,hp,he⟩

end Parafree.Pro.Homology.Revised.Vogel

end
