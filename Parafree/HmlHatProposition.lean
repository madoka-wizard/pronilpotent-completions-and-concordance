module

public import Parafree.HmlHatTuple
public import Parafree.HmlLatticeExamples
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The images of a universal tuple determine continuous maps
-/

noncomputable section

namespace Parafree.Adic.Hat

open Pro.Homology Pro.Homology.Revised.Genus
open scoped Classical

variable {α G H Q : Type} [Group G] [Group H] [Group Q] {p r : ℕ}

def Marking (p : ℕ) (x : Fin r → G) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup p Q → UniversalTuple x Q

variable {x : Fin r → G}

theorem Marking.unique (hx : Marking p x) [Finite Q] (hq : IsPGroup p Q)
    {a b : Completion G p →* Q} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ i, a (unit G p (x i)) = b (unit G p (x i))) : a = b := by
  have he : a.comp (unit G p) = b.comp (unit G p) := (hx Q hq).1 (funext h)
  exact Hat.unique ha hb (DFunLike.congr_fun he)

theorem Marking.extend (hx : Marking p x) (hp : p.Prime) [Finite Q] (hq : IsPGroup p Q)
    (v : Fin r → Q) :
    ∃ a : Completion G p →* Q, Continuous a ∧ ∀ i, a (unit G p (x i)) = v i := by
  obtain ⟨t,ht⟩ := (hx Q hq).2 v
  obtain ⟨a,⟨hc,he⟩,_⟩ := universal hp hq t
  exact ⟨a,hc,fun i => (DFunLike.congr_fun he (x i)).trans (congrFun ht i)⟩

theorem finite_piece (hp : p.Prime) (i : Limit.Stage α) :
    Finite (Limit.Piece p i) ∧ IsPGroup p (Limit.Piece p i) :=
  ProP.term_finite (α := ↥i.1) hp i.2

theorem Marking.factors (hx : Marking p x) (hp : p.Prime)
    {i j : Limit.Stage (Fin r)} (h : i ≤ j)
    {a : Completion G p →* Limit.Piece p i} {b : Completion G p →* Limit.Piece p j}
    (ha : Continuous a) (hb : Continuous b)
    (ea : ∀ t, a (unit G p (x t)) = Limit.project p i (FreeGroup.of t))
    (eb : ∀ t, b (unit G p (x t)) = Limit.project p j (FreeGroup.of t))
    {w : FreeGroup (Fin r)} {y : Completion G p} (hw : Limit.project p j w = b y) :
    Limit.project p i w = a y := by
  obtain ⟨k,hk,hk'⟩ := Pro.through (Limit.project p j) (Limit.project p i) b
    (Limit.project_anti p h) (fun y => Limit.project_surjective _ _ (b y))
  have hc : Continuous k := by
    obtain ⟨m,hm⟩ := hb
    exact ⟨m,hm.trans hk⟩
  let _ := (finite_piece hp i).1
  have he : k = a := hx.unique (finite_piece hp i).2 hc ha
    (fun t => (hk' _ _ (eb t).symm).trans (ea t).symm)
  exact (hk' _ _ hw).symm.trans (DFunLike.congr_fun he y)

end Parafree.Adic.Hat

end

/-!
## Assembly of the two continuous homomorphisms
-/

noncomputable section

namespace Parafree.Adic.Hat

open Pro.Homology Pro.Homology.Revised.Genus
open scoped Classical

variable {α G H Q : Type} [Group G] [Group H] [Group Q] {p r : ℕ}

variable {x : Fin r → G}

theorem Marking.forward (hx : Marking p x) (hp : p.Prime) :
    ∃ f : Completion G p →* Limit.Free (Fin r) p,
      (∀ i, Continuous ((Limit.atStage p i).comp f)) ∧
        ∀ j, f (unit G p (x j)) = Limit.gen (Fin r) p j := by
  have h (i : Limit.Stage (Fin r)) :
      ∃ q : Completion G p →* Limit.Piece p i, Continuous q ∧
        ∀ t, q (unit G p (x t)) = Limit.project p i (FreeGroup.of t) := by
    let _ := (finite_piece hp i).1
    exact hx.extend hp (finite_piece hp i).2 _
  choose q hc he using h
  have hq (y : Completion G p) : (fun i => q i y) ∈ Limit.points (Fin r) p := by
    intro i j
    obtain ⟨w,hw⟩ := Limit.project_surjective p (i ⊔ j) (q (i ⊔ j) y)
    exact ⟨w,hx.factors hp le_sup_left (hc i) (hc _) (he i) (he _) hw,
      hx.factors hp le_sup_right (hc j) (hc _) (he j) (he _) hw⟩
  let f : Completion G p →* Limit.Free (Fin r) p :=
    MonoidHom.mk' (fun y => ⟨_,hq y⟩) (fun y z =>
      Subtype.ext (funext fun i => map_mul (q i) y z))
  exact ⟨f,hc,fun j => Subtype.ext (funext fun i => he i j)⟩

theorem backward [Group.FG G] (x : Fin r → G) (hp : p.Prime) :
    ∃ f : Limit.Free (Fin r) p →* Completion G p,
      (∀ j, Limit.Continuous ((atLevel G p j).comp f)) ∧
        ∀ i, f (Limit.gen (Fin r) p i) = unit G p (x i) := by
  have h (j : ℕ) : ∃ q : Limit.Free (Fin r) p →* Piece G p j, Limit.Continuous q ∧
      ∀ t, q (Limit.gen (Fin r) p t) = proj G p j (x t) := by
    let _ := (finite_stage (G := G) hp j).1
    exact (Limit.universal hp (finite_stage (G := G) hp j).2 (proj G p j ∘ x) (Set.toFinite _)).exists
  choose q hc he using h
  have hq (y : Limit.Free (Fin r) p) : (fun j => q j y) ∈ points G p := by
    intro i j hij
    have hd : Limit.Continuous ((down G p hij).comp (q j)) := by
      obtain ⟨m,hm⟩ := hc j
      exact ⟨m,fun z hz => MonoidHom.mem_ker.mpr
        (by rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp (hm hz),map_one])⟩
    have he' : (down G p hij).comp (q j) = q i := Limit.unique hd (hc i) (fun t => by
      rw [MonoidHom.comp_apply,he,he];rfl)
    exact DFunLike.congr_fun he' y
  let f : Limit.Free (Fin r) p →* Completion G p :=
    MonoidHom.mk' (fun y => ⟨_,hq y⟩) (fun y z =>
      Subtype.ext (funext fun j => map_mul (q j) y z))
  exact ⟨f,hc,fun i => Subtype.ext (funext fun j => he j i)⟩

end Parafree.Adic.Hat

end

/-!
## Identification of the inverse limits on a finite free basis
-/

noncomputable section

namespace Parafree.Adic.Hat

open Pro.Homology Pro.Homology.Revised.Genus
open scoped Classical

variable {α G H Q : Type} [Group G] [Group H] [Group Q] {p r : ℕ}

theorem left [Group.FG G] {x : Fin r → G} (hx : Marking p x) (hp : p.Prime)
    {f : Completion G p →* Limit.Free (Fin r) p} {g : Limit.Free (Fin r) p →* Completion G p}
    (hf : ∀ i, Continuous ((Limit.atStage p i).comp f))
    (hg : ∀ j, Limit.Continuous ((atLevel G p j).comp g))
    (he : ∀ t, g (f (unit G p (x t))) = unit G p (x t)) :
    Function.LeftInverse g f := by
  intro y
  apply Subtype.ext
  funext j
  have hc : Continuous (((atLevel G p j).comp g).comp f) := by
    obtain ⟨i,hi⟩ := hg j
    obtain ⟨m,hm⟩ := hf i
    exact ⟨m,fun z hz => hi (show f z ∈ (Limit.atStage p i).ker from hm hz)⟩
  let _ := (finite_stage (G := G) hp j).1
  have h := hx.unique (finite_stage (G := G) hp j).2 hc (continuous_level G p j)
    (fun t => congrArg (atLevel G p j) (he t))
  exact DFunLike.congr_fun h y

theorem right
    {f : Completion G p →* Limit.Free (Fin r) p} {g : Limit.Free (Fin r) p →* Completion G p}
    (hf : ∀ i, Continuous ((Limit.atStage p i).comp f))
    (hg : ∀ j, Limit.Continuous ((atLevel G p j).comp g))
    (he : ∀ t, f (g (Limit.gen (Fin r) p t)) = Limit.gen (Fin r) p t) :
    Function.RightInverse g f := by
  intro y
  apply Subtype.ext
  funext i
  have hc : Limit.Continuous (((Limit.atStage p i).comp f).comp g) := by
    obtain ⟨j,hj⟩ := hf i
    obtain ⟨m,hm⟩ := hg j
    exact ⟨m,fun z hz => hj (show g z ∈ (atLevel G p j).ker from hm hz)⟩
  have h := Limit.unique hc (show Limit.Continuous (Limit.atStage p i) from ⟨i,le_rfl⟩)
    (fun t => congrArg (Limit.atStage p i) (he t))
  exact DFunLike.congr_fun h y

theorem Marking.realize [Group.FG G] {x : Fin r → G} (hx : Marking p x) (hp : p.Prime) :
    ∃ b : FreeIso G (Fin r) p, ∀ t, b.e (unit G p (x t)) = Limit.gen (Fin r) p t := by
  obtain ⟨f,hf,ef⟩ := hx.forward hp
  obtain ⟨g,hg,eg⟩ := backward x hp
  let e : Completion G p ≃* Limit.Free (Fin r) p :=
    { toFun := f, invFun := g, map_mul' := map_mul f
      left_inv := left hx hp hf hg (fun t => by rw [ef,eg])
      right_inv := right hf hg (fun t => by rw [eg,ef]) }
  exact ⟨⟨e,hf,hg⟩,ef⟩

theorem free_iff [Group.FG G] (hp : p.Prime) : IsFree G p ↔ FreeCompletion G p := by
  constructor
  · rintro ⟨α,⟨b⟩⟩
    exact b.tuple hp
  · rintro ⟨r,x,hx⟩
    obtain ⟨b,_⟩ := Marking.realize (x := x) (p := p) hx hp
    exact ⟨Fin r,⟨b⟩⟩

end Parafree.Adic.Hat

end

/-!
## Proposition 7.1 for an isomorphism of pro-p groups and the passage in Theorem D
-/

noncomputable section

namespace Parafree.Adic.Hat

open Pro.Homology Pro.Homology.Revised.Genus
open scoped Classical

variable {α G H Q : Type} [Group G] [Group H] [Group Q] {p r : ℕ}

open CategoryTheory.Limits

/-- A version using the injectivity of the canonical map and the isomorphism of inverse limits. -/
theorem proposition71 [Group.FG G] (hp : p.Prime) (hi : Function.Injective (unit G p))
    (hf : IsFree G p) : ∀ j : ℕ, 2 ≤ j → IsZero (groupHomology (Surface.trivial ℤ G) j) :=
  Revised.Genus.proposition71 hp (residual hp hi) ((free_iff hp).mp hf)

theorem of_counts [Group.FG G] (hp : p.Prime) (h : CountsPLifts.{0,0} G p r) :
    Nonempty (FreeIso G (Fin r) p) := by
  obtain ⟨x,hx⟩ := counts_tuple hp h
  obtain ⟨b,_⟩ := Marking.realize (x := x) (p := p) hx hp
  exact ⟨b⟩

theorem both_free [Group.FG G] [Group.FG H] (same : Same G H)
    (h₂ : Subsingleton (Surface.second ℤ G)) (m : ℕ) :
    ∃ p r : ℕ, m < p ∧ p.Prime ∧ Nonempty (FreeIso G (Fin r) p) ∧
      Nonempty (FreeIso H (Fin r) p) := by
  obtain ⟨p,r,hm,hp,hg⟩ := good_primes G m
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨p,r,hm,hp,of_counts hp hg.counts,of_counts hp (same.lifts hp hg)⟩

/-- The forward implication, deduced here via the actual pro-p completions. -/
theorem via_completion [Group.FG G] [Group.FG H] (same : Same G H)
    (hh : Revised.Nil.RTFN H) (h₂ : Subsingleton (Surface.second ℤ G)) :
    ∀ j : ℕ, 2 ≤ j → IsZero (groupHomology (Surface.trivial ℤ H) j) := by
  obtain ⟨p,r,_,hp,_,hb⟩ := both_free same h₂ 0
  exact proposition71 hp (unit_injective hp (hh.residually hp)) ⟨Fin r,hb⟩

end Parafree.Adic.Hat

end

/-!
## Lemma 2.4 with the pro-p completion and coefficients over the prime field
-/

noncomputable section

namespace Parafree.Adic.Hat

open Pro.Homology Pro.Homology.Revised.Genus
open scoped Classical

variable {α G H Q : Type} [Group G] [Group H] [Group Q] {p r : ℕ}

open CategoryTheory.Limits

theorem lemma24 [Group.FG G] (hp : p.Prime) (h : IsFree G p)
    {U : Subgroup G} [U.Normal] {a : ℕ} (hi : U.index = p^a)
    {χ : U →* Multiplicative ℤ} (hs : Function.Surjective χ) [IsFreeGroup χ.ker] :
    Subsingleton (Surface.second ℤ U) ∧
      (IsZero (groupHomology (Rep.trivial (ZMod p) G (ZMod p)) 3) →
        Subsingleton (Surface.second ℤ G)) := by
  obtain ⟨r,x,hx⟩ := (free_iff hp).mp h
  have hh : CountsPLifts.{0,0} G p r := by
    intro D B _ _ _ _ hD hB π hπ f
    exact (hx D hD).card_lifts (hx B hB) π hπ f
  obtain ⟨hu,hg⟩ := Revised.Genus.lemma24 hh hp hi hs
  exact ⟨hu,fun h₃ => hg ((Lattice.same_trivial (ZMod p) G 2).mp h₃)⟩

end Parafree.Adic.Hat

end
