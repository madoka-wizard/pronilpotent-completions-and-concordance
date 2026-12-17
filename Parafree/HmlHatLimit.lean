module

public import Parafree.HmlAdicFree
public import Parafree.HmlPropositionSeven
public import Parafree.Retract
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The pro-p completion of an arbitrary finitely generated group
-/

noncomputable section

namespace Parafree.Adic.Hat

open Pro.Homology Pro.Homology.Revised.Genus
open scoped Classical

variable {α G H Q : Type} [Group G] [Group H] [Group Q] {p r : ℕ}

/-- We use the iterated Frattini subgroups. The finite p-group quotients of
a finitely generated group are cofinally represented by these stages. -/
abbrev Piece (G : Type) [Group G] (p n : ℕ) := G ⧸ pSeries G p n
abbrev proj (G : Type) [Group G] (p n : ℕ) := QuotientGroup.mk' (pSeries G p n)

theorem finite_stage [Group.FG G] (hp : p.Prime) (n : ℕ) :
    Finite (Piece G p n) ∧ IsPGroup p (Piece G p n) := by
  obtain ⟨b,hb⟩ := Pro.pfinite (G := G) hp n
  let _ : (pSeries G p n).FiniteIndex := Subgroup.finiteIndex_iff.mpr (hb ▸ pow_ne_zero b hp.ne_zero)
  exact ⟨inferInstance,IsPGroup.of_card ((pSeries G p n).index_eq_card.symm.trans hb)⟩

def down (G : Type) [Group G] (p : ℕ) {i j : ℕ} (h : i ≤ j) :
    Piece G p j →* Piece G p i :=
  QuotientGroup.lift _ (proj G p i) (by
    unfold proj
    rw [QuotientGroup.ker_mk']
    exact pSeries_antitone _ _ h)

def points (G : Type) [Group G] (p : ℕ) : Subgroup ((n : ℕ) → Piece G p n) where
  carrier := {x | ∀ i j (h : i ≤ j), down G p h (x j) = x i}
  one_mem' := fun _ _ _ => map_one _
  mul_mem' {x y} hx hy i j h := by
    change down G p h (x j * y j) = x i * y i
    rw [map_mul,hx _ _ h,hy _ _ h]
  inv_mem' {x} hx i j h := by
    change down G p h (x j)⁻¹ = (x i)⁻¹
    rw [map_inv,hx _ _ h]

abbrev Completion (G : Type) [Group G] (p : ℕ) := ↥(points G p)

def atLevel (G : Type) [Group G] (p n : ℕ) : Completion G p →* Piece G p n where
  toFun x := x.val n
  map_mul' _ _ := rfl
  map_one' := rfl

def unit (G : Type) [Group G] (p : ℕ) : G →* Completion G p where
  toFun x := ⟨fun n => proj G p n x,fun _ _ _ => rfl⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)

theorem approx (x : Completion G p) (j : ℕ) :
    ∃ a : G, ∀ i ≤ j, atLevel G p i (unit G p a) = atLevel G p i x := by
  obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective (pSeries G p j) (x.val j)
  exact ⟨a,fun i hi => (congrArg (down G p hi) ha).trans (x.property i _ hi)⟩

theorem unit_injective (hp : p.Prime) (hr : ResiduallyP G p) :
    Function.Injective (unit G p) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have he : x ∈ ⨅ n, pSeries G p n := Subgroup.mem_iInf.mpr fun i =>
    (QuotientGroup.eq_one_iff _).mp (congrArg (atLevel G p i) (MonoidHom.mem_ker.mp hx))
  rwa [hr.iInf_pSeries hp,Subgroup.mem_bot] at he

theorem residual [Group.FG G] (hp : p.Prime) (he : Function.Injective (unit G p)) :
    ResiduallyP G p := by
  intro x hx
  have hh : ∃ i, proj G p i x ≠ 1 := by
    by_contra! h
    exact hx (he ((Subtype.ext (funext h) : unit G p x = 1).trans (map_one _).symm))
  obtain ⟨i,hi⟩ := hh
  exact ⟨_,_,(finite_stage hp i).1,(finite_stage hp i).2,proj G p i,hi⟩

end Parafree.Adic.Hat

end

/-!
## Continuous maps out of the inverse limit
-/

noncomputable section

namespace Parafree.Adic.Hat

open Pro.Homology Pro.Homology.Revised.Genus
open scoped Classical

variable {α G H Q : Type} [Group G] [Group H] [Group Q] {p r : ℕ}

def Continuous (f : Completion G p →* Q) : Prop := ∃ i, (atLevel G p i).ker ≤ f.ker

theorem continuous_level (G : Type) [Group G] (p n : ℕ) :
    Continuous (atLevel G p n) := ⟨n,le_rfl⟩

theorem Continuous.post {f : Completion G p →* Q} (hf : Continuous f) (g : Q →* H) :
    Continuous (g.comp f) := by
  obtain ⟨i,hi⟩ := hf
  exact ⟨i,fun x hx => MonoidHom.mem_ker.mpr
    (by rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp (hi hx),map_one])⟩

theorem unique {q r : Completion G p →* Q} (hq : Continuous q) (hr : Continuous r)
    (h : ∀ a : G, q (unit G p a) = r (unit G p a)) : q = r := by
  obtain ⟨i,hi⟩ := hq
  obtain ⟨j,hj⟩ := hr
  apply MonoidHom.ext
  intro x
  obtain ⟨a,ha⟩ := approx x (max i j)
  exact (Pro.eq_on_fibers hi (ha i (le_max_left _ _))).symm.trans
    ((h a).trans (Pro.eq_on_fibers hj (ha j (le_max_right _ _))))

theorem universal [Finite Q] (hp : p.Prime) (hq : IsPGroup p Q) (t : G →* Q) :
    ∃! q : Completion G p →* Q, Continuous q ∧ q.comp (unit G p) = t := by
  obtain ⟨i,hi⟩ := pSeries_le_ker hp hq t
  let a := QuotientGroup.lift _ t hi
  have hc := (continuous_level G p i).post a
  exact ⟨_,⟨hc,rfl⟩,fun r h => unique h.1 hc (fun x => DFunLike.congr_fun h.2 x)⟩

/-- An isomorphism of the two inverse limits, with continuity in both directions
expressed by the neighbourhood bases of the identity. -/
structure FreeIso (G α : Type) [Group G] (p : ℕ) where
  e : Completion G p ≃* Limit.Free α p
  forward : ∀ i, Continuous ((Limit.atStage p i).comp e.toMonoidHom)
  backward : ∀ j, Limit.Continuous ((atLevel G p j).comp e.symm.toMonoidHom)

def IsFree (G : Type) [Group G] (p : ℕ) := ∃ α : Type, Nonempty (FreeIso G α p)

theorem forward_continuous (b : FreeIso G α p) {q : Limit.Free α p →* Q}
    (hq : Limit.Continuous q) : Continuous (q.comp b.e.toMonoidHom) := by
  obtain ⟨i,hi⟩ := hq
  obtain ⟨j,hj⟩ := b.forward i
  exact ⟨j,fun x hx => hi (show b.e x ∈ (Limit.atStage p i).ker from hj hx)⟩

theorem backward_continuous (b : FreeIso G α p) {q : Completion G p →* Q}
    (hq : Continuous q) : Limit.Continuous (q.comp b.e.symm.toMonoidHom) := by
  obtain ⟨i,hi⟩ := hq
  obtain ⟨j,hj⟩ := b.backward i
  exact ⟨j,fun x hx => hi (show b.e.symm x ∈ (atLevel G p i).ker from hj hx)⟩

end Parafree.Adic.Hat

end
