module

public import Parafree.HmlComparison
public import Parafree.HmlCofiber
public import Parafree.HmlSpaceGroups
public import Parafree.HmlActualCone
public import Parafree.HmlDimensionTest
public import Parafree.HmlNaturalOrr
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## A bouquet of two-spheres and its universal family of generators
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace TwoSpheres

open Comparison

variable {α : Type} {X : ℕ → Type} [∀ i, Group (X i)] [Simplicial X] {n : ℕ}

/-- With trivial attaching circles every boundary is identified to the sole vertex.
The nonbasepoint n-simplices are α × Interior n. -/
def trivial (α : Type) : α → Unit := fun _ => 1

abbrev W (α : Type) := Cells.K (trivial α)
abbrev L (α : Type) := Loop (trivial α)

theorem low (x : L α 0) : x = 1 := by
  induction x using Kan.induction (trivial α) with
  | one => rfl
  | mul _ _ h h' => rw [h,h',one_mul]
  | inv _ h => rw [h,inv_one]
  | bar v => exact path_triv _ (Subsingleton.elim _ _)
  | disk a i hi => omega

def routes (α : Type) : Paths (L α) where
  up := 1
  left x := (low _).trans (low x).symm
  right _ := low _

theorem connected (α : Type) : Connected (L α) := by
  intro x
  rw [low x]
  exact Subgroup.one_mem _

def mainCell (a : α) : Z (L α) 1 :=
  ⟨slit (trivial α) 1 a 1,mem_Z.mpr fun _ _ => low _⟩

abbrev basisClass (a : α) := cl (mainCell a)

theorem determine {D : Type} [AddCommGroup D] (u v : GroupAt (L α) 0 →+ D)
    (h : ∀ a, u (basisClass a) = v (basisClass a)) : u = v := by
  let p := routes α
  have he : u.comp p.toClass = v.comp p.toClass := by
    apply on_paths
    · intro w
      rw [path_triv _ (Subsingleton.elim _ _),ab_one,map_zero,map_zero]
    · intro a i hi
      have hh := p.transport_cycle (mainCell a)
      have h' : p.toClass (ab (mainCell a).val) = basisClass a :=
        (p.toClass_ab _).trans (congrArg Additive.ofMul hh)
      rw [show i = 0 by omega,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
      change u (p.toClass (ab (mainCell a).val)) = v (p.toClass (ab (mainCell a).val))
      rw [h',h]
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := cl_surj x
  have hz := DFunLike.congr_fun he (ab z.val)
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,p.toClass_ab,p.transport_cycle] at hz
  exact hz

def spheres (z : α → Z X 1) : Cofiber.Data (trivial α) X where
  base := { map := fun _ => 1
            natural := fun _ _ => (map_one _).symm }
  edge := (Z X 1).subtype.comp (FreeGroup.lift z)
  left x := mem_Z.mp ((FreeGroup.lift z) x).property _ (by decide)
  right x := mem_Z.mp ((FreeGroup.lift z) x).property _ (by decide)

theorem realize (v : α → GroupAt X 0) :
    ∃ f : Morph (L α) X, ∀ a, f.atGroup 0 (basisClass a) = v a := by
  choose z hz using fun a => cl_surj (v a)
  let t := spheres z
  refine ⟨t.glue,fun a => ?_⟩
  have he : t.glue.sphere (mainCell a) = z a := by
    apply Subtype.ext
    have hh := congrArg (fun b => Cofiber.Data.edge b (FreeGroup.of a)) t.section_glue
    change t.glue.map 1 (Cofiber.disks _ (FreeGroup.of a)) = ((FreeGroup.lift z) (FreeGroup.of a)).val at hh
    rw [Cofiber.disks_of,FreeGroup.lift_apply_of] at hh
    exact hh
  change cl (t.glue.sphere (mainCell a)) = _
  rw [he,hz]

end TwoSpheres

end Parafree.Pro.Homology.Kan

end

/-!
## The pointed homotopy type of the bouquet by a map of simplicial groups
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace TwoSpheres

open Comparison

variable {α : Type} {X : ℕ → Type} [∀ i, Group (X i)] [Simplicial X] {n : ℕ}

theorem first_bijective (b : Module.Basis α ℤ (GroupAt X 0))
    (f : Morph (L α) X) (h : ∀ a, f.atGroup 0 (basisClass a) = b a) :
    Function.Bijective (f.atGroup 0) := by
  let g := b.constr ℤ basisClass
  have hg (i : α) : g (b i) = basisClass i := b.constr_basis ℤ _ _
  have he : g.toAddMonoidHom.comp (f.atGroup 0) = AddMonoidHom.id _ := by
    apply determine
    intro i
    change g (f.atGroup 0 (basisClass i)) = basisClass i
    rw [h,hg]
  have hx : (f.atGroup 0).toIntLinearMap.comp g = LinearMap.id := by
    apply b.ext
    intro i
    change f.atGroup 0 (g (b i)) = b i
    rw [hg,h]
  exact ⟨Function.LeftInverse.injective (g := g) (fun x => DFunLike.congr_fun he x),
    fun y => ⟨g y,DFunLike.congr_fun hx y⟩⟩

theorem data (α : Type) [Module.Free ℤ (GroupAt (L α) 0)] : Nonempty (Moore (L α)) := by
  refine ⟨routes α,fun _ => Central.freeAb _,inferInstance,fun n hn => ?_⟩
  exact exact_at _ hn (vanishes (e := (1 : Unit →* P Unit)) (fun _ _ _ => Subsingleton.elim _ _)
    (Surface.trivial ℤ _) (n+2) (by omega))

def Weak (u : Morph (L α) X) : Prop :=
  ∀ i, Function.Bijective (u.pi i)

theorem weak_equivalence [∀ i, IsFreeGroup (X i)] (M : Moore X)
    (b : Module.Basis α ℤ (GroupAt X 0)) :
    ∃ f : Morph (L α) X, (∀ a, f.atGroup 0 (basisClass a) = b a) ∧ Weak f := by
  obtain ⟨f,h⟩ := realize b
  let e := AddEquiv.ofBijective (f.atGroup 0) (first_bijective b f h)
  let _ := M.first
  let _ : Module.Free ℤ (GroupAt (L α) 0) := Module.Free.of_equiv e.symm.toIntLinearEquiv
  obtain ⟨N⟩ := data α
  refine ⟨f,h,?_⟩
  intro i
  cases i with
  | zero =>
    have : Subsingleton (Pi X 0) := simply_connected fun x =>
      mem_B.mpr ⟨M.paths.up x,fun i hi => by rw [show i = 0 by omega]; exact M.paths.right x,
        M.paths.left x⟩
    have := simply_connected (connected α)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨1,Subsingleton.elim _ _⟩⟩
  | succ i =>
    have he := Comparison.compare N M f e (fun x => rfl) i
    exact ⟨fun x y hxy => Additive.ofMul.injective (he.1
      (show f.atGroup i (Additive.ofMul x) = f.atGroup i (Additive.ofMul y)
       from congrArg Additive.ofMul hxy)),fun y => by
        obtain ⟨x,hx⟩ := he.2 (Additive.ofMul y)
        exact ⟨x.toMul,congrArg Additive.toMul hx⟩⟩

end TwoSpheres

end Parafree.Pro.Homology.Kan

end

/-!
## The simplicial quotient description of the source of the comparison
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace TwoSpheres

open Cells

variable {α : Type} {S : Shape}

def wedgePoint (α : Type) (n : ℕ) := simplex (trivial α) n (fun _ => 1)
def top (a : α) := diskCell (trivial α) a (show Valid 2 2 id from ⟨monotone_id,le_rfl⟩)

theorem boundary {n : ℕ} (a : α) {f : ℕ → ℕ} (hf : Valid n 2 f) (h : ¬Full n f) :
    (W α).pull f hf (top a) = wedgePoint α n := by
  rw [top,pull_diskCell,disk_boundary _ _ h]
  exact congrArg (simplex (trivial α) n) (Subsingleton.elim _ _)

def project (S : Shape) (x : S.obj 0) (n : ℕ) : S.obj n :=
  S.pull (fun _ => 0) ⟨monotone_const,le_rfl⟩ x

def center (S : Shape) (x : S.obj 0) : Shape.Map (nerve Unit) S where
  atLevel n _ := project S x n
  natural {_ n} {_} hf _ := (S.trans (show Valid n 0 (fun _ => 0) from ⟨monotone_const,le_rfl⟩) hf x).symm

/-- Each triangle has all boundary simplices at the basepoint. -/
def Based (x : S.obj 0) (y : α → S.obj 2) : Prop :=
  ∀ a n (f : ℕ → ℕ) (hf : Valid n 2 f), ¬Full n f → S.pull f hf (y a) = project S x n

def quotientData (x : S.obj 0) (y : α → S.obj 2) (h : Based (S := S) x y) :
    Attaching.Data (meridians (trivial α)) S where
  onBase := center S x
  onDisk {_} a {f} hf _ := S.pull f hf (y a)
  natural a hf hg _ := S.trans hf hg (y a)
  boundary {n} a {f} hf ht _ := h a n f hf ht

theorem universal (x : S.obj 0) (y : α → S.obj 2) (h : Based (S := S) x y) :
    ∃! k : Shape.Map (W α) S, k.atLevel 0 (wedgePoint α 0) = x ∧
      ∀ a, k.atLevel 2 (top a) = y a := by
  let k := quotientData x y h
  refine ⟨k.glue,⟨?_,?_⟩,?_⟩
  · change project S x 0 = x
    exact (S.congr (hg := (show Valid 0 0 id from ⟨monotone_id,le_rfl⟩))
      (fun i hi => by change 0 = i; omega) x).trans (S.ident x)
  · intro a
    exact (k.on_simplex a (show Valid 2 2 id from ⟨monotone_id,le_rfl⟩) ()).trans (S.ident _)
  · intro v hv
    apply k.unique
    · intro n u
      have hu : u = (nerve Unit).pull (fun _ => 0) (show Valid n 0 (fun _ => 0) from ⟨monotone_const,le_rfl⟩)
          (bar 0 (fun _ => 1)) := tuple_eq (fun _ _ => Subsingleton.elim _ _)
      rw [hu]
      exact (v.natural (show Valid n 0 (fun _ => 0) from ⟨monotone_const,le_rfl⟩)
        (wedgePoint α 0)).trans (congrArg (S.pull _ _) hv.1)
    · intro n a t u
      cases u
      have he := v.natural t.property.1 (top a)
      rw [top,pull_diskCell] at he
      exact he.trans (congrArg (S.pull _ _) (hv.2 a))

end TwoSpheres

end Parafree.Pro.Homology.Kan

end

/-!
## The bouquet in Corollary A.1 in the Kan loop model
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace TwoSpheres

open Comparison CategoryTheory Family Simultaneous

/-- A weak equivalence in the model by Kan simplicial loop groups. -/
def SameType (S T : Shape) : Prop :=
  ∃ f : Morph S.Loops T.Loops, ∀ n : ℕ, Function.Bijective (f.pi n)

theorem bouquet_of_free (α : Type) [Finite α] [Nontrivial α]
    [Module.Free ℤ (Surface.second ℤ (P α))] :
    SameType (W Bits) (Cells.orr α) := by
  obtain ⟨e⟩ := Revised.Branches.rank_of_free_finite α
  let t := Cells.isoTwo α
  let b : Module.Basis Bits ℤ ((Cells.orr α).Positive 0) :=
    Module.Basis.ofRepr (t.toIntLinearEquiv.trans e)
  obtain ⟨p⟩ := paths_of_connected (Cells.orr_loop_connected α)
  let M : Moore (Cells.orr α).Loops :=
    ⟨p,fun _ => Central.freeAb _,Module.Free.of_basis b,Cells.orr_high α⟩
  obtain ⟨f,_,hf⟩ := weak_equivalence M b
  refine ⟨f.comp (Cells.compare (trivial Bits)),fun n => ?_⟩
  have he : (f.comp (Cells.compare (trivial Bits))).pi n =
      (f.pi n).comp (Cells.piEquiv (trivial Bits) n).toMonoidHom :=
    MonoidHom.ext fun x => Morph.pi_comp _ _ x
  rw [he]
  exact (hf n).comp (Cells.piEquiv (trivial Bits) n).bijective

theorem bouquet_of_pd (α : Type) [Finite α] [Nontrivial α]
    (hd : HasProjectiveDimensionLT (Surface.trivial ℤ (P α)) 3) :
    SameType (W Bits) (Cells.orr α) := by
  let _ := Revised.free_second hd
  exact bouquet_of_free α

end TwoSpheres

end Parafree.Pro.Homology.Kan

end
