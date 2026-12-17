module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

/-!
# Local transport on compact pairs

Cochains are functions on tuples of nearby points. Only their values
on a neighborhood of each point of the diagonal enter the proofs.
A finite partition in the homotopy parameter yields a relative prism
operator without choosing a triangulation of the space.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {S : Set X} {T : Set Y}

def Near (S : Set X) (P : Set X → Prop) : Prop :=
  ∀ x ∈ S, ∃ V ∈ 𝓝[S] x, P V

theorem local_cover (hS : IsCompact S) {H : I → X → Y}
    (hc : ContinuousOn (Function.uncurry H) (univ ×ˢ S))
    (hm : ∀ t, MapsTo (H t) S T) {P : Set Y → Prop} (hp : Near T P) (t : I) :
    ∃ U ∈ 𝓝 t, ∀ a ∈ U, ∀ b ∈ U,
      Near S (fun V => ∃ Z, P Z ∧ MapsTo (H a) V Z ∧ MapsTo (H b) V Z) := by
  classical
  have he (x : S) : ∃ U ∈ 𝓝 t, ∃ V : Set X, IsOpen V ∧ x.val ∈ V ∧
      ∃ Z, P Z ∧ ∀ a ∈ U, MapsTo (H a) (V ∩ S) Z := by
    obtain ⟨Z,hz,hP⟩ := hp _ (hm t x.property)
    have hh : ContinuousWithinAt (Function.uncurry H) (univ ×ˢ S) (t,x.val) :=
      hc _ ⟨mem_univ _,x.property⟩
    have hf : MapsTo (Function.uncurry H) (univ ×ˢ S) T := fun p h => hm p.1 h.2
    obtain ⟨u,hu,v,hv,h⟩ := mem_nhdsWithin_prod_iff.mp
      ((hh.tendsto_nhdsWithin hf) hz)
    rw [nhdsWithin_univ] at hu
    obtain ⟨w,hw,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hv
    refine ⟨u,hu,interior w,isOpen_interior,mem_interior_iff_mem_nhds.mpr hw,Z,hP,?_⟩
    intro a ha y hy
    exact h (show (a,y) ∈ u ×ˢ v from ⟨ha,hsub ⟨interior_subset hy.1,hy.2⟩⟩)
  choose u hu v hv hin Z hpZ hs using he
  obtain ⟨k,hk⟩ := hS.elim_finite_subcover v hv (fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,hin _⟩)
  refine ⟨⋂ x ∈ k, u x,(biInter_mem (s := u) k.finite_toSet).mpr (fun x _ => hu x),?_⟩
  intro a ha b hb x hx
  obtain ⟨p,hp',hpx⟩ := mem_iUnion₂.mp (hk hx)
  exact ⟨v p ∩ S,inter_mem (mem_nhdsWithin_of_mem_nhds ((hv p).mem_nhds hpx))
    self_mem_nhdsWithin,Z p,hpZ p,hs p a (mem_iInter₂.mp ha p hp'),
    hs p b (mem_iInter₂.mp hb p hp')⟩

theorem propagate (hS : IsCompact S) {H : I → X → Y}
    (hc : ContinuousOn (Function.uncurry H) (univ ×ˢ S))
    (hm : ∀ t, MapsTo (H t) S T) {P : Set Y → Prop} (hp : Near T P)
    (Q : I → Prop) (hq : Q 0)
    (step : ∀ a b, Near S (fun V => ∃ Z, P Z ∧ MapsTo (H a) V Z ∧ MapsTo (H b) V Z) →
      Q a → Q b) : Q 1 := by
  choose u hu he using local_cover hS hc hm hp
  obtain ⟨r,hr,hmono,⟨n,hn⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun t => interior (u t)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hu x)⟩)
  have h (m : ℕ) : Q (r m) := by
    induction m with
    | zero => rwa [hr]
    | succ i ih =>
      obtain ⟨t,ht⟩ := hs i
      exact step _ _ (he t _ (interior_subset (ht (left_mem_Icc.mpr (hmono (Nat.le_succ _)))))
        _ (interior_subset (ht (right_mem_Icc.mpr (hmono (Nat.le_succ _)))))) ih
  rw [← hn n le_rfl]
  exact h n

end Parafree.Pro.Homology.Transport

end
