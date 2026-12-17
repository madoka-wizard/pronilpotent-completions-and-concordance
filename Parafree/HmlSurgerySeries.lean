module

public import Parafree.HmlFinitePi

/-!
# Finite sequences of surgeries with marked attaching circles
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

variable {A B C : Type} [Group A] [Group B] [Group C] {f : A →* B}
    {g : B →* C} {S T : Set A}

structure KillsExactly (f : A →* B) (S : Set A) : Prop where
  onto : Function.Surjective f
  ker : f.ker = Subgroup.normalClosure S

theorem KillsExactly.next (h : KillsExactly f S) (hg : KillsExactly g (f '' T)) :
    KillsExactly (g.comp f) (S ∪ T) := by
  refine ⟨hg.onto.comp h.onto,le_antisymm ?_ ?_⟩
  · intro a ha
    have he := hg.ker
    rw [← Subgroup.map_normalClosure T f h.onto] at he
    have hm : f a ∈ Subgroup.map f (Subgroup.normalClosure T) := he ▸
      (show f a ∈ g.ker from ha)
    obtain ⟨b,hb,hba⟩ := Subgroup.mem_map.mp hm
    have hab : a / b ∈ f.ker := by
      rw [MonoidHom.mem_ker,map_div,hba,div_eq_mul_inv,mul_inv_cancel]
    rw [h.ker] at hab
    rw [Subgroup.normalClosure_union,← div_mul_cancel a b]
    have h₁ : Subgroup.normalClosure S ≤ Subgroup.normalClosure S ⊔ Subgroup.normalClosure T := le_sup_left
    have h₂ : Subgroup.normalClosure T ≤ Subgroup.normalClosure S ⊔ Subgroup.normalClosure T := le_sup_right
    exact Subgroup.mul_mem _ (h₁ hab) (h₂ hb)
  apply Subgroup.normalClosure_le_normal
  intro a ha
  change g (f a) = 1
  rcases ha with ha|ha
  · have he : f a = 1 := by
      rw [← MonoidHom.mem_ker,h.ker]
      exact Subgroup.subset_normalClosure ha
    rw [he,map_one]
  rw [← MonoidHom.mem_ker,hg.ker]
  exact Subgroup.subset_normalClosure (mem_image_of_mem f ha)

theorem KillsExactly.after (h : KillsExactly f S) (hg : Function.Bijective g) :
    KillsExactly (g.comp f) S :=
  ⟨hg.2.comp h.onto,(MonoidHom.ker_comp_of_injective _ _ hg.1).trans h.ker⟩

theorem KillsExactly.identify (h : KillsExactly f S) {q : A →* C}
    (hq : Function.Surjective q) (he : Subgroup.normalClosure S = q.ker) :
    ∃ e : B ≃* C, e.toMonoidHom.comp f = q := by
  let l := QuotientGroup.liftEquiv (Subgroup.normalClosure S) h.onto h.ker.symm
  let r := QuotientGroup.liftEquiv (Subgroup.normalClosure S) hq he
  refine ⟨l.symm.trans r,MonoidHom.ext fun a => ?_⟩
  change r (l.symm (f a)) = q a
  have hl : l ↑a = f a := QuotientGroup.liftEquiv_mk _ _ _ _
  rw [← hl,MulEquiv.symm_apply_apply]
  exact QuotientGroup.liftEquiv_mk _ _ _ _

section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {U V : Set X} {W Z : Set Y} {o : ↥(U ∩ V)} {p : ↥(W ∩ Z)}

theorem Replacement.circle (d : Replacement U V W Z o p)
    (l : FundamentalGroup ↥(W ∩ Z) p) (hl : ∀ z, ∃ n : ℤ, l ^ n = z) :
    KillsExactly d.surgery {d.attaching l} := by
  refine ⟨d.onto,?_⟩
  rw [d.kernel]
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨z,rfl⟩
    obtain ⟨n,rfl⟩ := hl z
    rw [map_zpow]
    exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (mem_singleton _)) _
  exact Subgroup.normalClosure_mono (singleton_subset_iff.mpr (mem_range_self _))

end

/-- Each geometric step records product coordinates, the actual gluing,
and the class chosen on the attaching region. Changes of basepoint or
coordinates and a final collar identification can be inserted freely. -/
inductive Series {A : Type} [Group A] :
    {B : Type} → [Group B] → (A →* B) → Set A → Prop
  | start : Series (MonoidHom.id A) ∅
  | rebase {B C : Type} [Group B] [Group C] {f : A →* B} {S : Set A}
      (h : Series f S) (e : B ≃* C) : Series (e.toMonoidHom.comp f) S
  | circle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
      {U V : Set X} {W Z : Set Y} {o : ↥(U ∩ V)} {p : ↥(W ∩ Z)}
      {f : A →* FundamentalGroup X o.val} {S : Set A}
      (h : Series f S) (d : Replacement U V W Z o p)
      (l : FundamentalGroup ↥(W ∩ Z) p) (hl : ∀ z, ∃ n : ℤ, l ^ n = z)
      (a : A) (ha : f a = d.attaching l) : Series (d.surgery.comp f) (S ∪ {a})
  | sphere {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
      {U V : Set X} {W Z : Set Y} {o : ↥(U ∩ V)} {p : ↥(W ∩ Z)}
      {f : A →* FundamentalGroup X o.val} {S : Set A}
      (h : Series f S) (d : Replacement U V W Z o p)
      (hs : TrivialPi ↥(W ∩ Z)) : Series (d.surgery.comp f) S

theorem Series.exact (h : Series f S) : KillsExactly f S := by
  induction h with
  | start => exact ⟨fun x => ⟨x,rfl⟩,by rw [Subgroup.normalClosure_empty,MonoidHom.ker_id]⟩
  | rebase _ e ih => exact ih.after e.bijective
  | circle _ d l hl a ha ih =>
    apply ih.next
    rw [image_singleton,ha]
    exact d.circle l hl
  | sphere _ d hs ih =>
    obtain ⟨e,he,_⟩ := d.sphere hs
    apply ih.after
    rw [← he]
    exact e.bijective

end Parafree.Pro.Homology.Transport

end

