module

public import Parafree.HmlTopSphere

/-!
# Theorem F(ii), the Cochran input from a compact topological exterior
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised CategoryTheory CategoryTheory.Limits

namespace Filled

variable {X α : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {U V : Set X} (F : Filled U V α)

/-- Every abelian marking of the meridians is realized by a homomorphism. -/
theorem mark {A : Type} [CommGroup A] (b : α → A) :
    ∃ t : FundamentalGroup ↥U F.o →* A, ∀ i, t (F.meridian i) = b i := by
  let q : A →* Unit := 1
  have hq : Function.Surjective q := fun _ => ⟨1,Subsingleton.elim _ _⟩
  have hc : q.ker ≤ Subgroup.center A :=
    fun _ _ => Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _
  choose v hv using fun i => (F.shortRim i).some.rep (F.point i) (assign (F.circle i) (b i))
  obtain ⟨w,hw,he⟩ := (F.parts.cut U).combine v (fun i => (hv i).flat)
  have ha : Agree (V ∩ U) 1 (fun x y => q (w x y)) :=
    fun _ _ => ⟨univ,univ_mem,fun _ _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨f,hf,_,ht⟩ := lift_general F.primitives q hq hc (Flat.one U) hw ha
  obtain ⟨t,h⟩ := hf.represents F.o
  refine ⟨t,fun i => ?_⟩
  have he' : Agree (F.rim i) f w := Near.mono ht ((F.parts.cut U).sub i)
  have hr := (hv i).congr (hf.mono (F.sub i)) (he'.trans (he i))
  exact (h.abelian hr (i := F.sub i) (F.route i) (generator (F.circle i))).trans
    (assign_generator _ _)

theorem full : Acyclic.Full F.free := by
  let a := Abelianization.of.comp F.free
  let k := (QuotientGroup.mk' a.range).comp Abelianization.of
  have h : k = 1 := F.kills k fun i =>
    (QuotientGroup.eq_one_iff _).mpr ⟨FreeGroup.of i,congrArg Abelianization.of (F.free_of i)⟩
  exact fun x => (QuotientGroup.eq_one_iff _).mp (DFunLike.congr_fun h x)

theorem stages : Orr.Stages F.free := by
  apply Stallings.Lifts.stages F.lifts
  obtain ⟨t,ht⟩ := F.mark (fun i => Abelianization.of (FreeGroup.of i))
  have he : t.comp F.free = Abelianization.of := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,F.free_of,ht]
  constructor
  · have hl : Function.LeftInverse (Abelianization.lift t) (Abelianization.map F.free) := by
      intro x
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (commutator (FreeGroup α)) x
      change Abelianization.lift t (Abelianization.of (F.free a)) = Abelianization.of a
      rw [Abelianization.lift_apply_of]
      exact DFunLike.congr_fun he a
    exact hl.injective
  intro x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (commutator (FundamentalGroup ↥U F.o)) x
  obtain ⟨b,hb⟩ := F.full a
  exact ⟨Abelianization.of b,hb⟩

theorem second_zero : IsZero (Surface.second ℤ (FundamentalGroup ↥U F.o)) :=
  ModuleCat.isZero_iff_subsingleton.mpr (Fibre.superperfect F.lifts)

variable {m : ℕ} (D : Filled U V (Fin m))

theorem cochran : SphereFilling.CochranData D.meridian := by
  have := D.fg
  have hn := D.normal
  have he : D.free ∘ FreeGroup.of = D.meridian := funext D.free_of
  have h := Stallings.cochran D.stages.first_iso D.second_zero (by rw [he]; exact hn)
  rw [he] at h
  exact h.2

/-- All the group and homology conditions for the quotient of the
actual fundamental group. The only marked maps used later are those
of an initial bordism over the quotient. -/
theorem theoremF_ii_topological :
    Group.FG (FundamentalGroup ↥U D.o) ∧
    Subgroup.normalClosure (range D.meridian) = ⊤ ∧
    IsIso (Orr.inducedH D.free 1) ∧ IsZero (Surface.second ℤ (FundamentalGroup ↥U D.o)) ∧
    Orr.Stages D.free ∧ SphereFilling.CochranData D.meridian ∧
    ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [PathConnectedSpace Y]
      (y : Y) (_ : Charts Y) (q : FundamentalGroup Y y →* red (FundamentalGroup ↥U D.o))
      (b : FundamentalGroup ↥U D.o →* FundamentalGroup Y y),
      q.comp b = reduceGroup _ → Controlled y q b := by
  refine ⟨D.fg,D.normal,D.stages.first_iso,D.second_zero,D.stages,D.cochran,?_⟩
  intro Y _ _ _ _ y l q b hb
  have := D.cochran.2.2.1
  exact marked_control y l q b hb

end Filled

end Parafree.Pro.Homology.Transport

end

