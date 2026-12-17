module

public import Parafree.HmlShortPath
public import Parafree.HmlFConsequences
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Nilpotent quotients for actual inclusions of topological exteriors

Restriction of the holonomy homomorphism recovers the quotient map at
the end of the cylinder. In particular, the lower central filtration
on the end is the pullback of the filtration on the exterior.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {X G : Type} [TopologicalSpace X] [Group G] {S U V B : Set X}

def incl (h : S ⊆ U) : C(↥S,↥U) := ⟨inclusion h,continuous_inclusion h⟩

open scoped Classical in
def ambient (S : Set X) (f : ↥S → ↥S → G) (x y : X) : G :=
  if hx : x ∈ S then if hy : y ∈ S then f ⟨x,hx⟩ ⟨y,hy⟩ else 1 else 1

omit [TopologicalSpace X] in
theorem ambient_val (f : ↥S → ↥S → G) (x y : S) :
    ambient S f x.val y.val = f x y := by
  simp [ambient,x.property,y.property]

theorem ambient_flat {f : ↥S → ↥S → G} (hf : Flat univ f) : Flat S (ambient S f) := by
  refine ⟨fun x => ?_,fun x hx => ?_⟩
  · by_cases hx : x ∈ S <;> simp [ambient,hx,hf.diag]
  obtain ⟨O,hO,hl⟩ := hf.local_law ⟨x,hx⟩ (mem_univ _)
  rw [nhdsWithin_univ] at hO
  refine ⟨Subtype.val '' O,?_,?_⟩
  · rw [nhdsWithin_eq_map_subtype_coe hx]
    exact Filter.image_mem_map hO
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩
  rw [ambient_val,ambient_val,ambient_val]
  exact hl a ha b hb c hc

def endMap (B U : Set X) : C(↥(B ∩ U),↥U) := incl inter_subset_right

theorem Cylinder.extend_pi (h : Cylinder U V B) (o : ↥(B ∩ U))
    (s : Short ↥(B ∩ U)) (n : ℕ) :
    ∃ t : FundamentalGroup ↥U (endMap B U o) →* Stage (FundamentalGroup ↥(B ∩ U) o) n,
      t.comp (FundamentalGroup.map (endMap B U) o) = quot _ n := by
  obtain ⟨L,hL,he⟩ := h.extend (ambient_flat (s.flat o)) n
  let i := endMap B U
  obtain ⟨t,ht⟩ := (hL.pull (fun x : U => x.val) continuous_subtype_val
    (fun x => x.property)).holonomy (i o)
  refine ⟨t,MonoidHom.ext fun g => ?_⟩
  obtain ⟨p,rfl⟩ := cls_surj g
  have ha := (s.travels o p).map (quot _ n)
  rw [map_inv] at ha
  have hf' : (fun x y : ↥(B ∩ U) => quot _ n (s.universal o x y)) =
      fun x y : ↥(B ∩ U) => quot _ n (Transport.ambient _ (s.universal o) x.val y.val) := by
    funext x y
    rw [ambient_val]
  rw [hf'] at ha
  have hb : Travels (fun x y : X => quot _ n (Transport.ambient _ (s.universal o) x y))
      (fun a => (p a).val) (quot _ n (cls p))⁻¹ := ha
  have hw := hb.congr (continuous_subtype_val.comp p.continuous) (fun a => (p a).property) he
  have hd := ht (p.map i.continuous)
  exact inv_injective (hd.unique hw)

theorem Cylinder.stage_injective (h : Cylinder U V B) (o : ↥(B ∩ U))
    (s : Short ↥(B ∩ U)) (n : ℕ) :
    Function.Injective (onStage (FundamentalGroup.map (endMap B U) o) n) := by
  obtain ⟨t,ht⟩ := h.extend_pi o s n
  intro x y heq
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral _ n) x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral _ n) y
  let j := FundamentalGroup.map (endMap B U) o
  have he' : quot _ n (j a) = quot _ n (j b) := heq
  have hk : (quot _ n).ker ≤ t.ker := by
    rw [quot,QuotientGroup.ker_mk']
    exact lowerCentral_le_ker _ (nil_stage _ _)
  exact (DFunLike.congr_fun ht a).symm.trans ((eq_on_fibers hk he').trans (DFunLike.congr_fun ht b))

theorem Cylinder.residual_pi (h : Cylinder U V B) (o : ↥(B ∩ U))
    (s : Short ↥(B ∩ U)) (g : FundamentalGroup ↥(B ∩ U) o) :
    g ∈ Revised.residual _ ↔ FundamentalGroup.map (endMap B U) o g ∈ Revised.residual _ := by
  simp only [Revised.residual,Subgroup.mem_iInf]
  constructor
  · exact fun hg n => lower_map _ n (hg n)
  intro hg n
  apply quot_eq_one.mp
  apply h.stage_injective o s n
  rw [onStage_quot,quot_eq_one.mpr (hg n),map_one]

end Parafree.Pro.Homology.Transport

end

