module

public import Parafree.HmlTopVanKampen

/-!
# Surjectivity and the normal subgroup killed by gluing
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {A B C D : Type} [Group A] [Group B] [Group C] [Group D]

structure Push (i : A →* B) (k : A →* C) (j : B →* D) (r : C →* D) : Prop where
  comm : j.comp i = r.comp k
  exists_map {G : Type} [Group G] (φ : B →* G) (ψ : C →* G) :
    φ.comp i = ψ.comp k → ∃ ρ : D →* G, ρ.comp j = φ ∧ ρ.comp r = ψ
  uniq {G : Type} [Group G] {φ ψ : D →* G} :
    φ.comp j = ψ.comp j → φ.comp r = ψ.comp r → φ = ψ

namespace Push

variable {i : A →* B} {k : A →* C} {j : B →* D} {r : C →* D}

theorem surj (h : Push i k j r) (hk : Function.Surjective k) : Function.Surjective j := by
  have hm (b) : r b ∈ j.range := by
    obtain ⟨w,rfl⟩ := hk b
    exact ⟨i w,DFunLike.congr_fun h.comm w⟩
  let l := r.codRestrict j.range hm
  have he : j.rangeRestrict.comp i = l.comp k :=
    MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun h.comm x)
  obtain ⟨φ,hφ,hφ'⟩ := h.exists_map j.rangeRestrict l he
  have hid : j.range.subtype.comp φ = MonoidHom.id _ := by
    apply h.uniq
    · exact MonoidHom.ext fun x => congrArg Subtype.val (DFunLike.congr_fun hφ x)
    · exact MonoidHom.ext fun x => congrArg Subtype.val (DFunLike.congr_fun hφ' x)
  intro b
  have hb : (φ b).val = b := DFunLike.congr_fun hid b
  exact show b ∈ j.range from hb ▸ (φ b).property

/-- The kernel is the normal closure of precisely the attaching loops
that vanish on the second piece. -/
theorem kernel (h : Push i k j r) (hk : Function.Surjective k) :
    j.ker = Subgroup.normalClosure (i '' (k.ker : Set A)) := by
  let N := Subgroup.normalClosure (i '' (k.ker : Set A))
  apply le_antisymm
  · let q := QuotientGroup.mk' N
    have he : k.ker ≤ (q.comp i).ker := fun x hx =>
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨x,hx,rfl⟩)
    obtain ⟨t,ht⟩ := descend hk _ he
    obtain ⟨ρ,hρ,_⟩ := h.exists_map q t ht.symm
    intro x hx
    have hz : q x = 1 := by
      rw [← hρ,MonoidHom.comp_apply,show j x = 1 from hx,map_one]
    exact (QuotientGroup.eq_one_iff _).mp hz
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨x,hx,rfl⟩
  change j (i x) = 1
  rw [show j (i x) = r (k x) from DFunLike.congr_fun h.comm x,show k x = 1 from hx,map_one]

theorem unchanged (h : Push i k j r) (hk : Function.Bijective k) :
    Function.Bijective j := by
  refine ⟨(MonoidHom.ker_eq_bot_iff _).mp (bot_unique ?_),h.surj hk.2⟩
  rw [h.kernel hk.2]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨x,hx,rfl⟩
  have he : x = 1 := hk.1 ((show k x = 1 from hx).trans (map_one _).symm)
  exact Subgroup.mem_bot.mpr (by rw [he,map_one])

end Push

namespace Pieces

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {U V : Set X} (o : ↥(U ∩ V))

theorem vanKampen (h : Pieces U V) : Push (i o) (k o) (j o) (r o) where
  comm := square o
  exists_map := h.push o
  uniq := h.uniq o

theorem attach (h : Pieces U V) (hk : Function.Surjective (k o)) :
    Function.Surjective (j o) ∧
    (j o).ker = Subgroup.normalClosure (i o '' ((k o).ker : Set _)) :=
  ⟨(h.vanKampen o).surj hk,(h.vanKampen o).kernel hk⟩

theorem unchanged (h : Pieces U V) (hk : Function.Bijective (k o)) :
    Function.Bijective (j o) := (h.vanKampen o).unchanged hk

end Pieces

end Parafree.Pro.Homology.Transport

end

