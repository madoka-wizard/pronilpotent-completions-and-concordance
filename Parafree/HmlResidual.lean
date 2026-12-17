module

public import Parafree.HmlAcyclic
public import Parafree.ParafreeCoherence
import Lean.Elab.Tactic.Omega

/-!
# Unmarked nilpotent quotients and the residual quotient
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Revised

open Acyclic
open scoped commutatorElement

variable {G Q : Type} [Group G] [Group Q] {m : ℕ}

abbrev residual (G : Type) [Group G] := ⨅ n : ℕ, lowerCentral G n
abbrev red (G : Type) [Group G] := G ⧸ residual G
abbrev reduceGroup (G : Type) [Group G] := QuotientGroup.mk' (residual G)

/-- No markings and no compatibility between the isomorphisms are assumed. -/
def Genus (G : Type) [Group G] (m : ℕ) : Prop :=
  ∀ n : ℕ, Nonempty (Stage G n ≃* Stage (FreeGroup (Fin m)) n)

theorem ker_unit (G : Type) [Group G] : (unit G).ker = residual G := by
  apply Subgroup.ext
  intro x
  rw [MonoidHom.mem_ker,Subgroup.mem_iInf]
  constructor
  · intro hx i
    apply (QuotientGroup.eq_one_iff _).mp
    change proj G i (unit G x) = 1
    rw [hx,map_one]
  · intro hx
    apply coord_ext
    intro i
    rw [map_one,proj_unit]
    exact (QuotientGroup.eq_one_iff _).mpr (hx i)

/-- The quotient by a subgroup of the residual kernel has unchanged stages. -/
theorem stages_of_epimorphism {q : G →* Q} (hq : Function.Surjective q)
    (hk : q.ker ≤ residual G) (n : ℕ) : Function.Bijective (onStage q n) := by
  have he : (lowerCentral Q n).comap q = lowerCentral G n := by
    have hm : (lowerCentral G n).map q = lowerCentral Q n := by
      rw [lowerCentral,Subgroup.map_lowerCentralSeries,Subgroup.map_top_of_surjective q hq]
    rw [← hm,Subgroup.comap_map_eq,sup_eq_left.mpr (hk.trans (iInf_le _ n))]
  constructor
  · intro x y heq
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral G n) x
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral G n) y
    have h : q u / q v ∈ lowerCentral Q n := QuotientGroup.eq_iff_div_mem.mp heq
    apply QuotientGroup.eq_iff_div_mem.mpr
    rw [← he,Subgroup.mem_comap,map_div]
    exact h
  · intro y
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral Q n) y
    obtain ⟨x,rfl⟩ := hq u
    exact ⟨quot G n x,onStage_quot _ _ _⟩

theorem parafree_quotient {q : G →* Q} (hq : Function.Surjective q)
    (hk : q.ker = residual G) (h : Genus G m) : IsParafree Q m := by
  have hb := stages_of_epimorphism hq hk.le
  constructor
  · apply (Subgroup.eq_bot_iff_forall _).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := hq y
    apply (q.mem_ker).mp
    rw [hk,Subgroup.mem_iInf]
    intro n
    apply (QuotientGroup.eq_one_iff _).mp
    apply (hb n).1
    rw [map_one]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_iInf.mp hy n)
  · intro n
    obtain ⟨e⟩ := h n
    exact ⟨(MulEquiv.ofBijective _ (hb n)).symm.trans e⟩

theorem Genus.parafree (h : Genus G m) : IsParafree (red G) m :=
  parafree_quotient (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _) h

theorem presentation_of_parafree [Group.FG Q] (h : IsParafree Q m) :
    Group.IsFinitelyPresented Q := by
  let _ := h.coherent ⊤ (Group.fg_def.mp inferInstance)
  exact Group.IsFinitelyPresented.equiv Subgroup.topEquiv

theorem finite_normal_kernel [Group.FG G] [Group.IsFinitelyPresented Q] {q : G →* Q}
    (hq : Function.Surjective q) : q.ker.IsFinitelyNormallyGenerated := by
  obtain ⟨S,hS,p,hp⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp
    (inferInstance : Group.FG G)
  let _ : Finite S := hS.to_subtype
  obtain ⟨T,hT,h⟩ := finite_relators (π := q.comp p) (hq.comp hp)
  refine ⟨p '' T,hT.image p,?_⟩
  rw [← Subgroup.map_normalClosure T p hp,h]
  apply Subgroup.ext
  intro x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ha
  · intro hx
    obtain ⟨a,rfl⟩ := hp x
    exact ⟨a,hx,rfl⟩

end Parafree.Pro.Homology.Revised
