module

public import Parafree.HmlCocoreBoundary

/-!
# Open normal coordinates and the closed exterior of the slicing balls
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

variable {m : ℕ} {L : SphereLink m} {X : Type} [TopologicalSpace X] [T2Space X]

namespace Filling

variable (F : Filling L X)


abbrev Small := ↥(ball (0:ℂ) 1)

def chart (i : Fin m) (p : Small × D3) : F.Total :=
  F.patch i (inclusion ball_subset_closedBall p.1,p.2)

theorem chart_range (i : Fin m) :
    range (F.chart i) = F.attach.right '' {p | p.1 = i ∧ ‖p.2.1.val‖ < 1} := by
  ext y
  constructor
  · rintro ⟨⟨z,v⟩,rfl⟩
    exact ⟨(i,inclusion ball_subset_closedBall z,v),⟨rfl,mem_ball_zero_iff.mp z.property⟩,rfl⟩
  rintro ⟨⟨j,z,v⟩,⟨h,hz⟩,rfl⟩
  change j = i at h
  subst j
  exact ⟨(⟨z.val,mem_ball_zero_iff.mpr hz⟩,v),rfl⟩

theorem chart_open (i : Fin m) : IsOpenEmbedding (F.chart i) := by
  have h : IsEmbedding (fun p : Small × D3 =>
      (inclusion (ball_subset_closedBall (x := (0:ℂ)) (ε := 1)) p.1,p.2)) :=
    (IsEmbedding.inclusion ball_subset_closedBall).prodMap IsEmbedding.id
  refine ⟨(F.patch_closed i).isEmbedding.comp h,?_⟩
  rw [F.chart_range]
  apply Gluing.open_image
  · exact ((isOpen_discrete {i}).preimage continuous_fst).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd.fst).norm continuous_const)
  intro c hc
  exact (ne_of_lt hc.2) (skin_norm c.2.1)

def normal : Framing (Fin m) D3 Small F.Total where
  e := F.chart
  chart := F.chart_open
  separate := fun he => (Prod.mk.inj (F.attach.right_inj he)).1

def zeroPoint : Small := ⟨0,mem_ball_self zero_lt_one⟩

theorem central (i : Fin m) (v : D3) :
    F.normal.e i (zeroPoint,v) = F.cocore i v := rfl

def exterior : Set F.Total := (⋃ i, range (F.chart i))ᶜ

theorem exterior_eq : F.exterior = range F.attach.left := by
  ext y
  constructor
  · intro hy
    rcases F.attach.cases y with h | ⟨⟨i,z,v⟩,rfl⟩
    · exact h
    apply (F.on_old _).mpr
    apply (mem_closedBall_zero_iff.mp z.property).eq_of_not_lt
    intro hz
    apply hy
    exact mem_iUnion.mpr ⟨i,(F.chart_range i).symm ▸
      (show F.attach.right (i,z,v) ∈ F.attach.right '' {p | p.1 = i ∧ ‖p.2.1.val‖ < 1}
        from ⟨_,⟨rfl,hz⟩,rfl⟩)⟩
  intro hy hn
  obtain ⟨i,hi⟩ := mem_iUnion.mp hn
  rw [F.chart_range] at hi
  obtain ⟨z,hz,rfl⟩ := hi
  exact hz.2.ne ((F.on_old _).mp hy)

def collar : X ≃ₜ ↥F.exterior :=
  F.attach.emb_left.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr F.exterior_eq.symm)

def inclusionMap : C(Outside L,↥F.exterior) := (cmap F.collar).comp F.edge

theorem inclusion_value (z : Outside L) :
    (F.inclusionMap z).val = F.boundary z.val := (F.boundary_on_outside z).symm

theorem boundary_preimage (z : Round 4) :
    F.boundary z ∈ F.exterior ↔ z ∈ SphereLink.exterior L := by
  obtain ⟨a,rfl⟩ := (sphere_four L).surjective z
  rw [F.exterior_eq]
  rcases (original L).cases a with ⟨x,rfl⟩|⟨y,rfl⟩
  · change F.boundary x.val ∈ _ ↔ x.val ∈ _
    rw [F.boundary_on_outside]
    exact iff_of_true ⟨F.edge x,rfl⟩ x.property
  change F.boundary (tubes L y) ∈ _ ↔ tubes L y ∈ _
  rw [F.boundary_on_tubes,tube_outside]
  exact F.on_old (face y)

theorem projects {o : Outside L} (h : Projects F.edge o) : Projects F.inclusionMap o :=
  h.post _ (homeo_pi F.collar _)

end Filling

end Slicing

end Parafree.Pro.Homology.Transport

end

