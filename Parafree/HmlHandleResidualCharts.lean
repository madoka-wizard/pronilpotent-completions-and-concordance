module

public import Parafree.HmlFiveSurgery

/-!
# How every unused normal chart survives a disjoint operation
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

namespace Handle

variable {X : Type} [TopologicalSpace X] {n : ℕ}

abbrev Family (n : ℕ) (X : Type) [TopologicalSpace X] :=
  Framing (Fin n) LoopSphere Four X

def single (L : Family n X) (i : Fin n) : Chart ℂ Four X where
  e _ := L.e i
  chart _ := L.chart i
  separate := fun {_ _ _ _} _ => Subsingleton.elim _ _

variable (L : Family (n+1) X)

abbrev firstChart := single L 0

theorem remains (j : Fin n) (z : Four × LoopSphere) : L.e j.succ z ∈ U (firstChart L) := by
  intro h
  obtain ⟨_,y,_,hy⟩ := mem_iUnion.mp h
  exact j.succ_ne_zero (L.separate (show L.e j.succ z = L.e 0 y from hy.symm))

def liftChart (j : Fin n) (z : Four × LoopSphere) : ↥(U (firstChart L)) :=
  ⟨L.e j.succ z,remains L j z⟩

variable [CompactSpace X] [T2Space X]

def suffixChart (j : Fin n) := (seam (firstChart L)).left ∘ liftChart L j

theorem suffix_open (j : Fin n) : IsOpenEmbedding (suffixChart L j) := by
  let d := seam (firstChart L)
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact d.emb_left.continuous.comp ((L.chart j.succ).continuous.subtype_mk _)
  · intro u v h
    have he : liftChart L j u = liftChart L j v := d.left_inj h
    exact (L.chart j.succ).injective (congrArg Subtype.val he)
  intro O hO
  apply isClosed_compl_iff.mp
  rw [d.closed_iff,preimage_compl,preimage_compl]
  have ha : d.left ⁻¹' (suffixChart L j '' O) =
      Subtype.val ⁻¹' (L.e j.succ '' O) := by
    ext x
    constructor
    · rintro ⟨u,hu,he⟩
      have hz : liftChart L j u = x := d.left_inj he
      exact ⟨u,hu,congrArg Subtype.val hz⟩
    rintro ⟨u,hu,he⟩
    exact ⟨u,hu,congrArg d.left (show liftChart L j u = x from Subtype.ext he)⟩
  have hb : d.right ⁻¹' (suffixChart L j '' O) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro y ⟨u,_,he⟩
    obtain ⟨z,hz,_⟩ := d.meet.mp (show d.left (liftChart L j u) = d.right y from he)
    have hz' : z.val = L.e j.succ u := congrArg Subtype.val hz
    obtain ⟨v,_,hv⟩ := z.property.2
    have hn : L.e 0 v = L.e j.succ u := hv.trans hz'
    exact j.succ_ne_zero (L.separate hn.symm)
  rw [ha,hb,compl_empty]
  exact ⟨(((L.chart j.succ).isOpenMap _ hO).preimage continuous_subtype_val).isClosed_compl,
    isClosed_univ⟩

def rest : Family n (Result (firstChart L)) where
  e := suffixChart L
  chart := suffix_open L
  separate := by
    intro i j z w h
    have he : liftChart L i z = liftChart L j w := (seam _).left_inj h
    exact Fin.succ_injective _ (L.separate (congrArg Subtype.val he))

end Handle

end Parafree.Pro.Homology.Transport

end

