module

public import Parafree.ProJoint
public import Parafree.ProOver
import Lean.Elab.Tactic.Omega

/-!
# Embedding the entire group algebra using finitely generated pieces
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u

open Fractions Filter

variable {α G : Type u} [Group G] {p : ℕ}

abbrev localGroup (s : Finset G) := Subgroup.closure (s : Set G)

theorem localFG (s : Finset G) : Group.FG (localGroup s) :=
  (Group.fg_iff_subgroup_fg _).mpr ⟨s,rfl⟩

theorem member (g : G) : ∀ᶠ i in towards G, g ∈ localGroup i :=
  (beyond {g}).mono fun _ h => Subgroup.subset_closure (h (Finset.mem_singleton_self _))

theorem approx_ring (a : GroupRing G p) : ∀ᶠ i in towards G,
    push p (localGroup i).subtype (projectTo p (localGroup i) a) = a := by
  filter_upwards [beyond a.coeff.support] with i hi
  exact MonoidAlgebra.mapDomain_comapDomain
    (fun g hg => ⟨⟨g,Subgroup.subset_closure (hi hg)⟩,rfl⟩) (localGroup i).subtype_injective

theorem approx_mul (a b : GroupRing G p) : ∀ᶠ i in towards G,
    projectTo p (localGroup i) (a*b) =
      projectTo p (localGroup i) a * projectTo p (localGroup i) b := by
  filter_upwards [approx_ring a,approx_ring b,approx_ring (a*b)] with i ha hb hc
  apply push_inj _ (localGroup i).subtype_injective
  rw [hc,map_mul,ha,hb]

abbrev ProductLimit (M : ∀ i : Finset G, Model (localGroup i) p) :=
  Joint (fun i => (M i).D)

variable (M : ∀ i : Finset G, Model (localGroup i) p) (L : ProductLimit M)

def restrictValue (a : GroupRing G p) (i : Finset G) : (M i).D :=
  (M i).ρ (projectTo p (localGroup i) a)

def jointEmbed : GroupRing G p →+* L.D where
  toFun a := L.out (restrictValue M a)
  map_zero' := by
    refine (L.eq_zero _).mpr (Eventually.of_forall fun i => ?_)
    simp [restrictValue]
  map_one' := by
    rw [← L.out.map_one,L.eq]
    refine Eventually.of_forall fun i => ?_
    have h := projectTo_in p (localGroup i) 1
    rw [map_one] at h
    exact (congrArg (M i).ρ h).trans (map_one _)
  map_add' a b := by
    rw [← map_add]
    exact congrArg L.out (funext fun i => by simp [restrictValue])
  map_mul' a b := by
    rw [← map_mul,L.eq]
    filter_upwards [approx_mul a b] with i hi
    simp [restrictValue,hi]

theorem joint_faithful : Function.Injective (jointEmbed M L) := by
  intro a b he
  have hh := (L.eq (restrictValue M a) (restrictValue M b)).mp he
  obtain ⟨i,hi,ha,hb⟩ := (hh.and ((approx_ring a).and (approx_ring b))).exists
  exact ha.symm.trans ((congrArg (push p (localGroup i).subtype) ((M i).faithful hi)).trans hb)

def jointModel : Model G p := ⟨L.D,jointEmbed M L,joint_faithful M L⟩

abbrev entry (x : G) (i : Finset G) : (M i).D := restrictValue M (regular G p x) i

theorem entry_apply {s : Finset G} {x : G} (h : x ∈ localGroup s) :
    entry M x s = (M s).act ⟨x,h⟩ := by
  have he := projectTo_in p (localGroup s) (regular _ p ⟨x,h⟩)
  rw [push_reg] at he
  exact congrArg (M s).ρ he

theorem joint_apply (x : G) : (jointModel M L).act x = L.out (entry M x) := rfl

end Parafree.Pro
