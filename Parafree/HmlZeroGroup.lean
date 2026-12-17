module

public import Parafree.HmlHighAttachment

/-!
# The exterior and framed zero surgery have canonically isomorphic fundamental groups
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing


variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]

theorem recognize_map (b : C(X,Y)) (o : X) (q : FundamentalGroup X o →* G)
    {f : X → X → G} {w : Y → Y → G} (hw : Flat univ w)
    (he : ∀ x y, w (b x) (b y) = f x y)
    (hq : ∀ p : Path o o, Travels f p (q (cls p))⁻¹) :
    ∃ π : FundamentalGroup Y (b o) →* G,
      π.comp (FundamentalGroup.map b o) = q := by
  obtain ⟨π,hπ⟩ := hw.holonomy (b o)
  refine ⟨π,MonoidHom.ext fun g => ?_⟩
  obtain ⟨p,rfl⟩ := cls_surj g
  have hh : Travels (fun x y => w (b x) (b y)) p
      (π (FundamentalGroup.map b o (cls p)))⁻¹ := hπ (p.map b.continuous)
  rw [show (fun x y => w (b x) (b y)) = f from funext fun x => funext (he x)] at hh
  exact inv_injective (hh.unique (hq p))

variable {m : ℕ} (L : SphereLink m)

def zeroFamily : Attachment m (Outside L) LoopSphere Three :=
  ⟨port L,port_closed L⟩

theorem zero_flat {f : Outside L → Outside L → G} (hf : Flat univ f) :
    ∃ w : Zero L → Zero L → G, Flat univ w ∧ ∀ x y, w (zeroIn x) (zeroIn y) = f x y := by
  have := loop_connected
  have : SimplyConnectedSpace (Skin Three) := round_simple 0
  exact (zeroFamily L).high hf loop_basis (round_basis 1)

theorem zero_group (o : Outside L) :
    Function.Bijective (FundamentalGroup.map zeroIn o) := by
  have := loop_connected
  have : SimplyConnectedSpace (Skin Three) := round_simple 0
  have := outside_compact L
  have : PathConnectedSpace (Outside L) :=
    isPathConnected_iff_pathConnectedSpace.mp (SphereLink.connected L)
  obtain ⟨s⟩ := (SphereLink.local_basis L).charts.short
  obtain ⟨w,hw,h⟩ := zero_flat L (s.flat o)
  obtain ⟨π,hπ⟩ := recognize_map zeroIn o (MonoidHom.id _) hw h (s.travels o)
  refine ⟨?_,(zeroFamily L).onto o⟩
  exact Function.LeftInverse.injective (f := FundamentalGroup.map zeroIn o)
    (g := π) (DFunLike.congr_fun hπ)

def zeroEquiv (o : Outside L) :
    FundamentalGroup (Outside L) o ≃* FundamentalGroup (Zero L) (zeroIn o) :=
  MulEquiv.ofBijective _ (zero_group L o)

theorem zero_path : PathConnectedSpace (Zero L) := by
  have := loop_connected
  have : ContractibleSpace D3 :=
    (convex_closedBall (0:Three) 1).contractibleSpace ⟨0,mem_closedBall_self zero_le_one⟩
  have : PathConnectedSpace (Outside L) :=
    isPathConnected_iff_pathConnectedSpace.mp (SphereLink.connected L)
  obtain ⟨u⟩ := (inferInstance : Nonempty LoopSphere)
  have := round_path 1
  obtain ⟨v⟩ := (inferInstance : Nonempty (Round 2))
  let d := zeroFamily L
  have reach (x : d.Space) : ∃ y, Joined (d.into y) x := by
    rcases d.cover x with ⟨y,rfl⟩ | ⟨i,p,rfl⟩
    · exact ⟨y,Joined.refl _⟩
    refine ⟨d.wall i (u,v),?_⟩
    rw [show d.into (d.wall i (u,v)) = d.piece i (u,rim v) from d.weld.glue _]
    exact (PathConnectedSpace.joined _ _).map (d.piece i).continuous
  obtain ⟨o⟩ := (inferInstance : Nonempty (Outside L))
  refine ⟨⟨zeroIn o⟩,fun x y => ?_⟩
  obtain ⟨a,ha⟩ := reach x
  obtain ⟨b,hb⟩ := reach y
  exact ha.symm.trans (((PathConnectedSpace.joined a b).map d.into.continuous).trans hb)

end Slicing

end Parafree.Pro.Homology.Transport

end

