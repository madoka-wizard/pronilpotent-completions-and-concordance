module

public import Parafree.HmlVogelNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Transferring graph homology from the bar complex to its nerve
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan

variable {X Y W : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [∀ i, Group (W i)]
  [Simplicial X] [Simplicial Y] [Simplicial W] {u : Morph X Y}
  {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}

open Kan.Cells Kan.Bouquet CategoryTheory.Limits

theorem GraphHomology.retract (hy : GraphHomology Y) (f : Morph X Y)
    (g : Morph Y X) (h : g.comp f = Morph.ident X) : GraphHomology X := by
  intro i x hx
  obtain ⟨y,hy⟩ := hy i (abMap (f.map (i+1)) x) (by rw [← bd_natural,hx,map_zero])
  refine ⟨abMap (g.map (i+2)) y,?_⟩
  rw [← bd_natural,hy]
  obtain ⟨a,rfl⟩ := ab_surjective x
  exact congrArg ab (congrArg (fun m : Morph X X => m.map (i+1) a) h)

theorem no_disks (x : Ab (BarSpace.BG G n)) :
    into (BarSpace.none G) n (out (BarSpace.none G) n x) = x := by
  obtain ⟨a,rfl⟩ := ab_surjective x
  induction a using Kan.induction (BarSpace.none G) with
  | one => rw [ab_one,map_zero,map_zero]
  | mul a b ha hb => rw [ab_mul,map_add,map_add,ha,hb]
  | inv a ha => rw [ab_inv,map_neg,map_neg,ha]
  | bar v => exact into_out (BarSpace.none G) v
  | disk a => exact Empty.elim a

theorem graph_bar (h : ∀ i : ℕ, 2 ≤ i → IsZero (groupHomology (Orr.trivial G) i)) :
    GraphHomology (BarSpace.BG G) := by
  intro i x hx
  have he := no_disks x
  let μ := BarSpace.none G
  have hc : diff G (i+1) (out μ (i+1) x) = 0 := by
    rw [diff_out μ x he,hx,map_zero,neg_zero]
  have hv := (vanishing_iff (Surface.trivial ℤ G) (i+1)).mp (h _ (by omega))
  simp only [ChainComplex.of_d] at hv
  obtain ⟨y,hy⟩ := hv _ hc
  change (groupHomology.inhomogeneousChains (Surface.trivial ℤ G)).d
    (i+2+1) (i+2) y = out μ (i+1) x at hy
  rw [groupHomology.inhomogeneousChains.d_def] at hy
  change diff G (i+2) y = out μ (i+1) x at hy
  exact ⟨-(into μ (i+2) y),by rw [map_neg,← into_diff,hy]; exact he⟩

theorem graph_nerve (h : ∀ i : ℕ, 2 ≤ i → IsZero (groupHomology (Orr.trivial G) i)) :
    GraphHomology (nerve G).Loops := by
  have he := (graph_bar h).retract (Cells.compare (BarSpace.none G))
    (Cells.reverse (BarSpace.none G)) (reverse_compare _)
  apply he.retract (toEmpty G).loops (removeEmpty G).loops
  rw [← Shape.Map.loops_comp,
    show (removeEmpty G).comp (toEmpty G) = Shape.Map.unit _ from rfl,Shape.Map.loops_ident]

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## The bouquet and transports of normal generation and the first homology
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan Kan.Cells Kan.Bouquet Kan.Edge

variable {X Y W : Shape} {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}

variable {α : Type}

def πrose (α : Type) : FreeGroup α ≃* Fundamental (rose α) :=
  (piRose α).trans (fundamentalIso _)

theorem graph_rose (α : Type) : GraphHomology (rose α).Loops := by
  intro i
  apply exact_of_faces
  intro x hx
  have he : x = degen 0 (face 0 x) := by
    obtain ⟨x,rfl⟩ := ab_surjective x
    obtain ⟨w,rfl⟩ := twig_onto x
    change ab _ = ab (s 0 (d 0 (twig α (i+1) w)))
    rw [d,restrict_twig (skip_valid _ _),s,restrict_twig (dup_valid (Nat.zero_le _))]
  rw [hx 0 (by omega),map_zero] at he
  exact ⟨0,(map_zero _).trans he.symm⟩

theorem ab_bijective (e : F ≃* G) : Function.Bijective (abMap e.toMonoidHom) := by
  have hl (a : Ab F) : abMap e.symm.toMonoidHom (abMap e.toMonoidHom a) = a := by
    obtain ⟨x,rfl⟩ := ab_surjective a
    exact congrArg ab (e.symm_apply_apply _)
  have hr (a : Ab G) : abMap e.toMonoidHom (abMap e.symm.toMonoidHom a) = a := by
    obtain ⟨x,rfl⟩ := ab_surjective a
    exact congrArg ab (e.apply_symm_apply _)
  exact ⟨Function.LeftInverse.injective hl,Function.RightInverse.surjective hr⟩

theorem ab_comp (g : G →* K) (f : F →* G) (x : Ab F) :
    abMap (g.comp f) x = abMap g (abMap f x) := by
  obtain ⟨x,rfl⟩ := ab_surjective x
  rfl

theorem normal_pre {f : G →* K} (h : NormalBasis f) {g : F →* G}
    (hg : Function.Surjective g) : NormalBasis (f.comp g) := by
  apply normal_iff.mpr
  intro T _ t ht
  apply h.kill
  intro y
  obtain ⟨x,rfl⟩ := hg y
  exact ht x

theorem ab_comp_bijective {g : G →* K} {f : F →* G}
    (hg : Function.Bijective (abMap g)) (hf : Function.Bijective (abMap f)) :
    Function.Bijective (abMap (g.comp f)) := by
  rw [show ⇑(abMap (g.comp f)) = (abMap g) ∘ (abMap f) from funext (ab_comp g f)]
  exact hg.comp hf

theorem ab_of_stages {f : F →* G} (h : Orr.Stages f) :
    Function.Bijective (abMap f) := by
  have hh := Stallings.ab_iso f (Orr.h_one f (Orr.stage_full h) (Orr.linkMap h)
    (Orr.link_meridian h))
  exact ⟨fun _ _ h => Additive.toMul.injective (hh.1 (congrArg Additive.toMul h)),
    fun y => by
      obtain ⟨x,hx⟩ := hh.2 y.toMul
      exact ⟨Additive.ofMul x,congrArg Additive.ofMul hx⟩⟩

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## The pointed bouquet is a finite simplicial set
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan Kan.Cells Kan.Bouquet Kan.Edge

variable {X Y W : Shape} {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}

open CategoryTheory

theorem finite_cells (k n : ℕ) : Finite (Cell k n) := by
  let code (x : Cell k n) : Fin (n+1) → Fin (k+1) :=
    fun i => ⟨x.val i.val,Nat.lt_succ_of_le (x.property.1.le (Nat.le_of_lt_succ i.isLt))⟩
  apply Finite.of_injective code
  intro x y he
  apply Subtype.ext
  rw [← x.property.2.2,← y.property.2.2]
  funext i
  exact congrArg Fin.val (congrFun he ⟨min i n,by omega⟩)

theorem degenerate_rose {α : Type} (x : (rose α).obj (n+2)) :
    x ∈ (rose α).toSSet.degenerate (n+2) := by
  change W α 1 (n+2) at x
  have hh (i : Fin (n+2)) (y : W α 1 (n+1)) :
      (rose α).pull (dup i.val) (dup_valid (Nat.le_of_lt_succ i.isLt)) y ∈
        (rose α).toSSet.degenerate (n+2) := by
    have hs := SSet.σ_mem_degenerate (rose α).toSSet i y
    erw [Shape.sigma_apply (rose α) i y] at hs
    exact hs
  rcases x with _|⟨a,t⟩
  · exact hh 0 none
  by_cases h : t.val 1 = 0
  · obtain ⟨y,hy⟩ := first_edge t h a
    rw [← hy]
    exact hh 0 y
  have he : (rose α).pull (dup 1) (dup_valid (show 1 ≤ n+1 by omega)) (petal n a) = some (a,t) := by
    unfold rose petal
    rw [pull_cell,← cell_of]
    apply cell_eq
    intro i hi
    cases i with
    | zero => exact t.property.2.1.1.symm
    | succ i =>
      have h₁ := t.property.1.le hi
      have h₂ := t.property.1.1 (show 1 ≤ i+1 by omega)
      have hd : 1 ≤ dup 1 (i+1) := by unfold dup; split <;> omega
      change step 1 (dup 1 (i+1)) = t.val (i+1)
      rw [step,if_neg (by omega)]
      omega
  rw [← he]
  exact hh ⟨1,by omega⟩ (petal n a)

theorem finite_rose (α : Type) [Finite α] : (rose α).toSSet.Finite := by
  let _ : (rose α).toSSet.HasDimensionLT 2 := ⟨by
    intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm]
    exact top_unique fun _ _ => degenerate_rose _⟩
  apply SSet.finite_of_hasDimensionLT _ 2
  intro i _
  let _ := finite_cells 1 i
  exact Finite.of_injective (β := W α 1 i)
    (fun x : (rose α).toSSet.nonDegenerate i => (x.val : W α 1 i)) Subtype.val_injective

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## Finite test maps and the two extension properties
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan Kan.Cells Kan.Bouquet Kan.Edge

variable {X Y W : Shape} {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}

open Classifying

/-- Two certificates for a finite homotopy type. In the aspherical case
the finite representative is the orbit complex in the covering model. -/
def FiniteType (X : Shape) : Prop :=
  X.Reduced ∧ (X.toSSet.Finite ∨
    ∃ G : Type, ∃ _ : Group G, Group.FG G ∧ FiniteModel G ∧ Classifies G X.Loops)

theorem FiniteType.fg (h : FiniteType X) : Group.FG (Fundamental X) := by
  rcases h.2 with he|⟨G,_,_,_,⟨e⟩,_⟩
  · have : Finite (X.obj 1) := inferInstanceAs (Finite (X.toSSet.obj (Opposite.op ⟨1⟩)))
    have : Finite (X.Letters 0) := by unfold Shape.Letters; infer_instance
    have : Group.FG (X.Loops 0) := inferInstanceAs (Group.FG (FreeGroup (X.Letters 0)))
    exact Group.fg_of_surjective (QuotientGroup.mk'_surjective (B X.Loops 0))
  exact Group.fg_of_surjective
    (f := ((e.trans (fundamentalIso X))).toMonoidHom) (e.trans (fundamentalIso X)).surjective

theorem finite_nerve [Group.FG G] (h : FiniteModel G) : FiniteType (nerve G) :=
  ⟨reduced_nerve G,.inr ⟨G,inferInstance,inferInstance,h,classifies_nerve G⟩⟩

theorem finite_source (α : Type) [Finite α] : FiniteType (rose α) :=
  ⟨Bouquet.reduced α (by decide),.inl (finite_rose α)⟩

/-- The simply connected and acyclic cone test, expressed by normal
generation on fundamental groups and exactness of the relative integral
chains. No choice of a particular mapping cylinder is needed. -/
structure Test (f : X.Map Y) : Prop where
  domain : FiniteType X
  target : FiniteType Y
  normal : NormalBasis (πmap f.loops)
  acyclic : AcyclicMap f.loops

def StrictLocal (W : Shape) : Prop :=
  ∀ {X Y : Shape} {f : X.Map Y}, Test f → ∀ u : X.Map W, ∃! v : Y.Map W, v.comp f = u

/-- Consequence of local extension up to pointed homotopy that is
sufficient to recognize an arbitrary model. -/
def LocalOnGroups (W : Shape) : Prop :=
  ∀ {X Y : Shape} {f : X.Map Y}, Test f → ∀ u : X.Map W,
    ∃ v : Y.Map W, ∀ n, (v.comp f).loops.pi n = u.loops.pi n

theorem StrictLocal.weaken (h : StrictLocal W) : LocalOnGroups W := by
  intro X Y f hf u
  obtain ⟨v,hv,_⟩ := h hf u
  exact ⟨v,fun _ => by rw [hv]⟩

theorem limit_local (G : Type) [Group G] : StrictLocal (nerve (Completion G)) :=
  fun h u => local_limit h.acyclic.1 u

theorem algebraic_local (G : Type) [Group G] :
    StrictLocal (nerve (model .algebraic G)) := by
  intro X Y f hf u
  let _ := hf.target.fg
  exact local_nerve hf.acyclic.1 hf.normal u

end Parafree.Pro.Homology.Revised.Vogel

end
