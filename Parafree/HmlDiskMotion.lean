module

public import Parafree.HmlDiskFamilies

/-!
# A common relative deformation for all disk attachments
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

variable {m : ℕ} {X T E : Type} [TopologicalSpace X] [TopologicalSpace T]
    [NormedAddCommGroup E]

namespace Attachment

variable [CompactSpace T] [T2Space T] [ProperSpace E] (d : Attachment m X T E)


variable [NormedSpace ℝ E]

def radial : C((Fin m × T × UnitDisk E) × I,d.Space) :=
  ⟨fun z => d.piece z.1.1 (z.1.2.1,Radial.expand z.1.2.2 z.2),
   d.weld.emb_right.continuous.comp (continuous_fst.fst.prodMk
    (continuous_fst.snd.fst.prodMk
      (Radial.expand_continuous.comp (continuous_fst.snd.snd.prodMk continuous_snd))))⟩

def rest : C(X × I,d.Space) := ⟨fun z => d.into z.1,d.into.continuous.comp continuous_fst⟩

def motion : C(d.Space,C(I,d.Space)) :=
  d.weld.desc d.rest.curry d.radial.curry d.rest.curry.continuous d.radial.curry.continuous
    (fun c => by
      apply ContinuousMap.ext
      intro t
      change d.weld.left (d.attach c) =
        d.weld.right (c.1,c.2.1,Radial.expand (rim c.2.2) t)
      rw [Radial.fix_edge]
      exact d.weld.glue c)

def push : C(d.Space,d.Space) :=
  ⟨fun z => d.motion z 1,d.motion.continuous.eval continuous_const⟩

theorem start (x : d.Space) : d.motion x 0 = x := by
  rcases d.weld.cases x with ⟨a,rfl⟩|⟨⟨i,u,v⟩,rfl⟩
  · rfl
  change d.weld.right (i,u,Radial.expand v 0) = _
  rw [Radial.at_start]

theorem moves (x : d.Space) : ∃ U ∈ 𝓝 x,
    MapsTo d.push U (range d.into) ∨ ∃ i, MapsTo d.push U (range (d.piece i)) := by
  by_cases h : x ∈ range d.into
  · let C : Set (Fin m × T × UnitDisk E) := {p | ‖p.2.2.val‖ ≤ 1/2}
    have hh : IsClosed C := isClosed_le
      (continuous_subtype_val.comp continuous_snd.snd).norm continuous_const
    have hn : x ∉ d.weld.right '' C := by
      rintro ⟨⟨i,u,v⟩,hp,rfl⟩
      have he : ‖v.val‖ = 1 := (d.piece_inter i (u,v)).mp h
      change ‖v.val‖ ≤ 1/2 at hp
      linarith
    refine ⟨_,(d.weld.emb_right.isClosedMap _ hh).isOpen_compl.mem_nhds hn,Or.inl ?_⟩
    intro y hy
    rcases d.weld.cases y with ⟨a,rfl⟩ | ⟨⟨i,u,v⟩,rfl⟩
    · exact ⟨a,rfl⟩
    have hv : 1/2 ≤ ‖v.val‖ := le_of_not_ge fun k => hy ⟨(i,u,v),k,rfl⟩
    exact (d.piece_inter i (u,Radial.expand v 1)).mpr (Radial.expand_end v hv)
  obtain ⟨i,⟨u,v⟩,rfl⟩ := (d.cover x).resolve_left h
  let U : Set (Fin m × T × UnitDisk E) := {z | z.1 = i ∧ ‖z.2.2.val‖ < 1}
  have hu : IsOpen U := ((isOpen_discrete {i}).preimage continuous_fst).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd.snd).norm continuous_const)
  have hn : ‖v.val‖ < 1 := (mem_closedBall_zero_iff.mp v.property).lt_of_ne
    (fun he => h ((d.piece_inter i _).mpr he))
  have ho := d.weld.open_image hu (fun c hc => hc.2.ne (skin_norm c.2.2))
  refine ⟨_,ho.mem_nhds ⟨(i,u,v),⟨rfl,hn⟩,rfl⟩,Or.inr ⟨i,?_⟩⟩
  rintro _ ⟨⟨j,z,w⟩,⟨he,_⟩,rfl⟩
  change j = i at he
  subst j
  exact ⟨(z,Radial.expand w 1),rfl⟩

end Attachment

end Slicing

end Parafree.Pro.Homology.Transport

end

