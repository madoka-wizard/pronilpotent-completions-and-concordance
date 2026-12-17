module

public import Parafree.HmlCone
import Lean.Elab.Tactic.Omega

/-!
# The common lower central quotients and the residual image of a link group
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Orr

open CategoryTheory CategoryTheory.Limits

variable {F L : Type} [Group F] [Group L]

/-- The algebraic datum supplied by all lower central quotients, including
the compatibility of their isomorphisms with the chosen meridians. -/
def Stages (j : F →* L) : Prop := ∀ n : ℕ, Function.Bijective (onStage j n)

variable {j : F →* L} (h : Stages j)

def inverse (n : ℕ) := (MulEquiv.ofBijective (onStage j n) (h n)).symm

theorem lower_inverse {i k : ℕ} (hi : i ≤ k) (x : L) :
    down F hi (inverse h k (quot L k x)) = inverse h i (quot L i x) := by
  apply (h i).1
  rw [← onStage_down]
  change down L hi ((MulEquiv.ofBijective _ (h k)) (inverse h k _)) =
    (MulEquiv.ofBijective _ (h i)) (inverse h i _)
  rw [inverse,inverse,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply,down_quot]

def linkMap : L →* Completion F :=
  (Pro.universal (fun n => (inverse h n).toMonoidHom.comp (quot L n))
    (fun _ _ hi x => lower_inverse h hi x)).choose

theorem link_coord (n : ℕ) (x : L) :
    proj F n (linkMap h x) = inverse h n (quot L n x) :=
  (Pro.universal (fun m => (inverse h m).toMonoidHom.comp (quot L m))
    (fun _ _ hi x => lower_inverse h hi x)).choose_spec.1 n x

theorem link_meridian (a : F) : linkMap h (j a) = unit F a := by
  apply coord_ext
  intro n
  rw [link_coord,proj_unit,← onStage_quot]
  exact (MulEquiv.ofBijective (onStage j n) (h n)).symm_apply_apply (quot F n a)

theorem link_kernel : (linkMap h).ker = ⨅ n, lowerCentral L n := by
  ext x
  rw [MonoidHom.mem_ker,Subgroup.mem_iInf]
  constructor
  · intro hx n
    apply quot_eq_one.mp
    apply (inverse h n).injective
    rw [← link_coord,hx,map_one,map_one]
  · intro hx
    apply coord_ext
    intro n
    rw [link_coord,quot_eq_one.mpr (hx n),map_one,map_one]

theorem stage_full (h : Stages j) : Acyclic.Full j := by
  intro x
  obtain ⟨y,hy⟩ := (h 1).2 (quot L 1 x)
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral F 1) y
  have he : quot L 1 (j a) = quot L 1 x := hy
  have ht : (quot L 1).ker ≤ (Abelianization.of : L →* Abelianization L).ker := by
    rw [quot,QuotientGroup.ker_mk']
    exact lowerCentral_le_ker _ (Subgroup.lowerCentralSeries_one_eq_bot_iff.mpr inferInstance)
  exact ⟨a,eq_on_fibers ht he⟩

abbrev image := (linkMap h).range
abbrev onto := (linkMap h).rangeRestrict
abbrev meridians := (onto h).comp j

theorem onto_full : Acyclic.Full (meridians h) := by
  intro b
  obtain ⟨x,rfl⟩ := (linkMap h).rangeRestrict_surjective b
  obtain ⟨a,ha⟩ := stage_full h x
  exact ⟨a,congrArg (Abelianization.map (onto h)) ha⟩

theorem longitude {x : L} (hx : ∀ i, x ∈ lowerCentral L i) : onto h x = 1 :=
  Subtype.ext (MonoidHom.mem_ker.mp (by rw [link_kernel]; exact Subgroup.mem_iInf.mpr hx))

theorem image_quotient : Nonempty ((L ⧸ (⨅ n, lowerCentral L n)) ≃* image h) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq (link_kernel h).symm).trans
    (QuotientGroup.quotientKerEquivRange (linkMap h))⟩

end Parafree.Pro.Homology.Orr
