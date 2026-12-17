module

public import Parafree.HmlLinnellFlag
public import Parafree.HmlSliceLemmaTwo
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Keeping the other cosets apart throughout the coefficient extraction
-/

noncomputable section

namespace Parafree.Fractions.Linnell

universe u

open scoped Classical
open HahnSeries

attribute [local instance] Skew.division

variable {G : Type u} [Group G] {p : ℕ} {M : Model G p}
  {H J N K S : Subgroup G} {x y : M.D}


variable (R : Refinement M) (S : Subgroup G)

theorem Away.right {W : Subring M.D} (h : Away M S J W x)
    {t : G} (ht : t ∈ J ⊓ S) : Away M S J W (x*M.act t⁻¹) := by
  induction h with
  | zero => rw [zero_mul];exact .zero
  | @term x g hx hj hs =>
    rw [mul_assoc,← map_mul]
    exact .term hx (J.mul_mem hj (J.inv_mem ht.1))
      (fun he => hs ((S.mul_mem_cancel_right (S.inv_mem ht.2)).mp he))
  | add _ _ h k => rw [add_mul];exact .add h k

theorem Away.hull (h : R.admissible N) (F : CyclicFlag J N) (ho : Away M S J (ring R S h F) x) :
    x ∈ hull M.act J := by
  induction ho with
  | zero => exact zero_mem _
  | term hx hj _ =>
    exact mul_mem (hull_mono inf_le_left (mem_hull R S h F hx)) (in_hull hj)
  | add _ _ a b => exact add_mem a b

theorem Away.bottom (h : R.admissible N) (ho : Away M S N (ring R S h (.nil N)) x) :
    Exterior M.act (N ⊓ S) (M.on (N ⊓ S)).range x := by
  induction ho with
  | zero => exact .zero
  | term hx _ hs => exact .term hx (fun h => hs h.2)
  | add _ _ a b => exact .add a b

theorem Away.take (h : R.admissible N) (A : CyclicStep H J) (F : CyclicFlag H N)
    (ho : Away M S J (ring R S h (.step A F)) x) :
    Away M S H (ring R S h F) (A.take (F.over (R.independent h)) x) := by
  induction ho with
  | zero => rw [CyclicStep.take,Axis.take_zero]; exact .zero
  | @term x g hx hj hg =>
    rcases ((mem_next R S h A F).mp hx).outside hj hg with hz|⟨t,ht,hn,c,hc,he⟩
    · rw [hz]; exact .zero
    rw [he]; exact .term hc ht hn
  | add a b ih ik =>
    rw [CyclicStep.take,Axis.take_add _ (CyclicStep.top (Away.hull R S h _ a))
      (CyclicStep.top (Away.hull R S h _ b))]
    exact .add ih ik

theorem disjoint (h : R.admissible N) (F : CyclicFlag J N)
    (hx : x ∈ ring R S h F) (ho : Away M S J (ring R S h F) x) : x = 0 := by
  induction F generalizing x with
  | nil J =>
    obtain ⟨a,he,ha⟩ := M.poly_out (J ⊓ S) (Away.bottom R S h ho)
    obtain ⟨b,hb⟩ := (show x ∈ (M.on (J ⊓ S)).range from hx)
    have he' : a = Fractions.push p (J ⊓ S : Subgroup G).subtype b :=
      M.faithful (he.trans hb.symm)
    rw [he',projectTo_in] at ha
    rw [← hb,ha,map_zero]
  | step A F ih =>
    by_contra hn
    obtain ⟨g,hg,_,hb,hne⟩ := ((mem_next R S h A F).mp hx).leading hn
    exact hne (ih h hb (Away.take R S h A F (Away.right S ho hg)))

include R in
theorem independent : Independent M.act S := by
  intro x hx ho
  obtain ⟨N,h,F,_,hx'⟩ := eventual R S hx R.top (.nil _)
  obtain ⟨K,h',T,hle,hk⟩ := eventual_outside R S ho h F
  exact disjoint R S h' T (hle hx') hk

end Parafree.Fractions.Linnell

end

/-!
## Independence for every subgroup and two independent primes
-/

noncomputable section

namespace Parafree.Pro

universe u

open Fractions

variable {α G : Type u} [Group G] {p : ℕ} {M : Model G p} {e : G →* P α}

theorem Compatible.linnell (h : Compatible e M) (S : Subgroup G) :
    Independent M.act S := Linnell.independent h.refinement S

/-- A common division ring before making a choice of index prime. -/
theorem linnell_field (α : Type u) (hp : p.Prime) :
    ∃ M : Model (P α) p, Compatible (MonoidHom.id _) M ∧ ∀ S, Independent M.act S := by
  obtain ⟨M,h⟩ := common_field α hp
  exact ⟨M,h,h.linnell⟩

end Parafree.Pro

namespace Parafree.Fractions.Slice

variable {G : Type} [Group G] {p : ℕ} {M : Model G p}

/-- Simultaneous form of 2.2 and 2.3. Here `p` is the characteristic and `q` is
the index prime. One may fix `p = 2` and let `q` vary. -/
theorem lemma23 [Group.FG G] [Nontrivial G] {α : Type} {e : G →* Pro.P α}
    (h : Pro.Compatible e M) {q : ℕ} (hq : q.Prime) (H : Subgroup G)
    (D : Finset M.D) (hD : ∀ x ∈ D, x ∈ hull M.act ⊤) :
    ∃ (T : Tower G) (P : System T M) (m : ℕ) (L : Window P m),
      Conclusion L q D ∧ IsFreeGroup L.W.char.ker ∧
      Nonempty (Adic.Star.CosetTree (kernelInclusion L.W.char) (Pro.dClosure M.act H)) := by
  obtain ⟨T,ht,_,_⟩ := Pro.Tower_data h.injective hq
  let P : System T M := ⟨h.prime,fun _ => h.linnell _⟩
  obtain ⟨A⟩ := h.family
  exact ⟨T,P,combined h.injective (fun i => (ht i).pindex hq) P A H D hD⟩

end Parafree.Fractions.Slice

end
