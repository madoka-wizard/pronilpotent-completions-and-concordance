module

public import Parafree.HmlCommonRegion

/-!
# The quotient by the freely represented attaching loops
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

namespace Handle

variable {X : Type} [TopologicalSpace X] {n : ℕ} (L : Family n X)
    (o : ↥(region L)) (w : Width × Round 3) (x : LoopSphere)
    (r : ∀ i, Path (copy L w i x) o) (p : Path x x)
    (a : Fin n → Path o.val o.val)

/-- Only free homotopy to the cores is required. -/
def Realizes {z : X} (L : Family n X) (a : Fin n → Path z z)
    {x : LoopSphere} (p : Path x x) : Prop :=
  ∀ i, Annulus (a i) (p.map (axis (single L i)).continuous)

theorem membership (hp : cls p = once x) (h : Realizes L a p)
    (H : Subgroup (FundamentalGroup X o.val)) (hn : H.Normal) (i : Fin n) :
    FundamentalGroup.map (valMap (region L)) o
        (loopClass (copy L w i) x (once x) (r i)) ∈ H ↔ cls (a i) ∈ H := by
  let := hn
  rw [← hp,loopClass,← natural]
  exact parallel_normal H (h i) (parallel_annulus (single L i) w p)
    ((r i).map (valMap (region L)).continuous)

theorem closure_eq (hp : cls p = once x) (h : Realizes L a p) :
    Subgroup.normalClosure (instructions (valMap (region L)) o (copy L w) x r) =
      Subgroup.normalClosure (range (cls ∘ a)) := by
  apply le_antisymm
  · refine @Subgroup.normalClosure_le_normal _ _ _ _ Subgroup.normalClosure_normal ?_
    rintro _ ⟨i,rfl⟩
    exact (membership L o w x r p a hp h (Subgroup.normalClosure (range (cls ∘ a))) Subgroup.normalClosure_normal i).mpr
      (Subgroup.subset_normalClosure (mem_range_self i))
  refine @Subgroup.normalClosure_le_normal _ _ _ _ Subgroup.normalClosure_normal ?_
  rintro _ ⟨i,rfl⟩
  exact (membership L o w x r p a hp h (Subgroup.normalClosure (instructions (valMap (region L)) o (copy L w) x r)) Subgroup.normalClosure_normal i).mp
    (Subgroup.subset_normalClosure (mem_range_self i))

variable [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem computed (hx : LocalBasis X) (hp : cls p = once x) (h : Realizes L a p) :
    let M := operated L hx w
    ∃ t : FundamentalGroup X o.val →* FundamentalGroup M.space (M.mark o),
      KillsExactly t (range (cls ∘ a)) ∧
      t.comp (FundamentalGroup.map (valMap (region L)) o) = FundamentalGroup.map M.mark o := by
  have := isPathConnected_iff_pathConnectedSpace.mp (region_path L hx)
  let u (i : Fin n) := PathConnectedSpace.somePath (copy L w i x) o
  obtain ⟨t,ht,he⟩ := finish_group (initial L hx) L (copy L w) w (placed L w) o x u
  exact ⟨t,⟨ht.onto,ht.ker.trans (closure_eq L o w x u p a hp h)⟩,he⟩

omit [ConnectedSpace X] in
theorem enumerate_kernel [PathConnectedSpace X] {Q : Type} [Group Q]
    [Group.IsFinitelyPresented Q] (z : X) (hx : LocalBasis X)
    (q : FundamentalGroup X z →* Q) (hq : Function.Surjective q) :
    ∃ (n : ℕ) (a : Fin n → Path z z), Subgroup.normalClosure (range (cls ∘ a)) = q.ker := by
  obtain ⟨S,hS,he⟩ := finite_loop_kernel z hx.charts q hq
  let := hS.fintype
  let e := (Fintype.equivFin ↥S).symm
  refine ⟨Fintype.card ↥S,Subtype.val ∘ e,?_⟩
  rw [range_comp,range_comp,e.surjective.range_eq,image_univ,Subtype.range_val,he]

end Handle

end Parafree.Pro.Homology.Transport

end

