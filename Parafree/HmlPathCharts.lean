module

public import Parafree.HmlLocalHolonomy

/-!
# Coherent short paths from local hypotheses

Local path connectedness and semilocal simple connectedness suffice.
The hypotheses in Charts are phrased entirely in terms of open sets,
paths and homotopies relative to endpoints.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X : Type} [TopologicalSpace X]

structure Charts (X : Type) [TopologicalSpace X] : Prop where
  paths (x : X) (O : Set X) : O ∈ 𝓝 x → ∃ V ∈ 𝓝 x, V ⊆ O ∧ IsPathConnected V
  homotopy (x : X) : ∃ W ∈ 𝓝 x, ∀ a b : X, ∀ p q : Path a b,
    (∀ t, p t ∈ W) → (∀ t, q t ∈ W) → p.Homotopic q

structure Short (X : Type) [TopologicalSpace X] where
  edge (a b : X) : Path a b
  local_path (x : X) : ∃ V ∈ 𝓝 x, ∃ W, V ⊆ W ∧
    (∀ a ∈ V, ∀ b ∈ V, ∀ t, edge a b t ∈ W) ∧
    ∀ a b : X, ∀ p q : Path a b, (∀ t, p t ∈ W) → (∀ t, q t ∈ W) → p.Homotopic q

theorem Charts.short [CompactSpace X] [T2Space X] [PathConnectedSpace X]
    (h : Charts X) : Nonempty (Short X) := by
  classical
  choose W hw hh using h.homotopy
  choose K hk hcl hsub using fun x => exists_mem_nhds_isClosed_subset (mem_interior_iff_mem_nhds.mp
    (show x ∈ interior (interior (W x)) from by rw [interior_interior]; exact mem_interior_iff_mem_nhds.mpr (hw x)))
  obtain ⟨k,hk'⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hk x)⟩)
  let L (x i : X) := if x ∈ K i then interior (W i) else (K i)ᶜ
  have hl (x i : X) : L x i ∈ 𝓝 x := by
    unfold L
    split
    · next hi =>
      exact isOpen_interior.mem_nhds (hsub i hi)
    · next hi => exact (hcl i).isOpen_compl.mem_nhds hi
  have hn (x : X) : (⋂ i ∈ k, L x i) ∈ 𝓝 x :=
    (biInter_mem (s := L x) k.finite_toSet).mpr fun i _ => hl x i
  choose V hv hv' hp using fun x => h.paths _ _ (hn x)
  have inside (t i a : X) (hi : i ∈ k) (ha : a ∈ V t) (hai : a ∈ K i) : V t ⊆ W i := by
    have ht : V t ⊆ L t i := fun _ hx => mem_iInter₂.mp (hv' t hx) i hi
    unfold L at ht
    split at ht
    · exact ht.trans interior_subset
    exact (ht ha hai).elim
  have select (a b : X) : ∃ p : Path a b, (∃ t, a ∈ V t ∧ b ∈ V t) →
      ∃ t, a ∈ V t ∧ ∀ u, p u ∈ V t := by
    by_cases he : ∃ t, a ∈ V t ∧ b ∈ V t
    · obtain ⟨t,ha,hb⟩ := he
      obtain ⟨p,hh⟩ := (hp t).joinedIn _ ha _ hb
      exact ⟨p,fun _ => ⟨t,ha,hh⟩⟩
    exact ⟨PathConnectedSpace.somePath _ _,fun he' => (he he').elim⟩
  choose E he using select
  refine ⟨E,fun x => ?_⟩
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hk' (mem_univ x))
  refine ⟨V x ∩ K i,inter_mem (hv x) (mem_interior_iff_mem_nhds.mp hx),W i,
    fun _ ha => interior_subset (hsub i ha.2),?_,hh i⟩
  intro a ha b hb u
  obtain ⟨t,ht,hu⟩ := he a b ⟨x,ha.1,hb.1⟩
  exact inside t i a hi ht ha.2 (hu u)

end Parafree.Pro.Homology.Transport

end
