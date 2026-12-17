module

public import Parafree.MagnusDepth
public import Parafree.HmlResidual
public import Parafree.LocalHyperbolic
public import Parafree.MagnusResidual
public import Mathlib.GroupTheory.GroupAction.ConjAct
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Nonvanishing of one coefficient of a reduced word in arbitrary rank
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

open Magnus

variable {α : Type} {g h : FreeGroup α} {w : List α}

def Alternates : List α → Prop
  | [] => True
  | i :: u => u.head? ≠ some i ∧ Alternates u

/-- Only the sequence of letters is recorded. Each exponent is nonzero. -/
inductive Blocks : FreeGroup α → List α → Prop
  | empty : Blocks 1 []
  | block (i : α) (z : ℤ) {u : List α} {a : FreeGroup α} (hz : z ≠ 0)
      (hi : u.head? ≠ some i) (h : Blocks a u) : Blocks (FreeGroup.of i ^ z * a) (i::u)

theorem Blocks.prepend (p : Blocks g w) (a : α) (z : ℤ) :
    ∃ t, Blocks (FreeGroup.of a ^ z * g) t := by
  by_cases hz : z = 0
  · rw [hz,zpow_zero,one_mul]
    exact ⟨_,p⟩
  by_cases ha : w.head? = some a
  · cases p with
    | empty => cases ha
    | block i k hk hi h =>
      have he : i = a := Option.some.inj ha
      subst i
      rw [← mul_assoc,← zpow_add]
      by_cases he : z+k = 0
      · rw [he,zpow_zero,one_mul]
        exact ⟨_,h⟩
      exact ⟨_,.block _ _ he hi h⟩
  exact ⟨_,.block _ _ hz ha p⟩

theorem Blocks.concat (p : Blocks g w) {u} (q : Blocks h u) : ∃ t, Blocks (g*h) t := by
  induction p with
  | empty => rw [one_mul]; exact ⟨_,q⟩
  | block i z _ _ _ ih =>
    obtain ⟨_,k⟩ := ih
    rw [mul_assoc]
    exact k.prepend _ _

theorem blocks (g : FreeGroup α) : ∃ t, Blocks g t := by
  induction g with
  | C1 => exact ⟨_,.empty⟩
  | of a => simpa using (Blocks.empty (α := α)).prepend a 1
  | inv_of a _ => simpa using (Blocks.empty (α := α)).prepend a (-1)
  | mul g h hg hh =>
    obtain ⟨_,p⟩ := hg
    obtain ⟨_,q⟩ := hh
    exact p.concat q

variable [DecidableEq α]

def eval (g : FreeGroup α) (u : List α) : ℤ := action g Magnus.unit u

theorem eval_step (i a : α) (g : FreeGroup α) (u : List α) :
    eval (FreeGroup.of i * g) (a::u) =
      eval g (a::u) + if i = a then eval g u else 0 := by
  unfold eval
  rw [map_mul,Equiv.Perm.mul_apply,action,FreeGroup.lift_apply_of]
  rfl

theorem unchanged (i : α) (g : FreeGroup α) (u : List α) (hi : u.head? ≠ some i)
    (z : ℤ) : eval (FreeGroup.of i ^ z * g) u = eval g u := by
  have he (x : FreeGroup α) : eval (FreeGroup.of i * x) u = eval x u := by
    cases u with
    | nil => simp [eval,action_nil]
    | cons a u =>
      rw [eval_step,if_neg (show i ≠ a from fun h => hi (h ▸ rfl)),add_zero]
  have hs (z : ℤ) : eval (FreeGroup.of i ^ (z+1) * g) u = eval (FreeGroup.of i ^ z * g) u := by
    rw [add_comm z 1,zpow_one_add,mul_assoc,he]
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih => rw [hs,ih]
  | pred n ih =>
    have hh := hs (-(n:ℤ)-1)
    rw [sub_add_cancel,ih] at hh
    exact hh.symm

end Parafree.Pro.Homology.Revised.Fibre

end

/-!
## Separation by the lower central series of a free group
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

open Magnus

variable {α G : Type} [Group G] {g : FreeGroup α} {w : List α}

section
variable [DecidableEq α]

theorem column (i : α) (g : FreeGroup α) (u : List α) (hi : u.head? ≠ some i) (z : ℤ) :
    eval (FreeGroup.of i ^ z * g) (i::u) = eval g (i::u) + z * eval g u := by
  have hs (k : ℤ) : eval (FreeGroup.of i ^ (k+1) * g) (i::u) =
      eval (FreeGroup.of i ^ k * g) (i::u) + eval g u := by
    rw [add_comm k 1,zpow_one_add,mul_assoc,eval_step,if_pos rfl,unchanged _ _ _ hi]
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih => rw [hs,ih,add_mul,one_mul,add_assoc]
  | pred n ih =>
    have hh := hs (-(n:ℤ)-1)
    rw [sub_add_cancel,ih] at hh
    rw [sub_mul,one_mul]
    omega

theorem Blocks.leading (p : Blocks g w) :
    Alternates w ∧ eval g w ≠ 0 ∧
      ∀ u, Alternates u → w.length < u.length → eval g u = 0 := by
  induction p with
  | empty =>
    refine ⟨True.intro,by simp [eval,Magnus.unit],?_⟩
    rintro (_|⟨a,u⟩) _ he
    · simp at he
    simp [eval,Magnus.unit]
  | @block i z w g hz hi _ ih =>
    have ha : Alternates (i::w) := ⟨hi,ih.1⟩
    refine ⟨ha,?_,?_⟩
    · rw [column _ _ _ hi,ih.2.2 _ ha (by simp),zero_add]
      exact mul_ne_zero hz ih.2.1
    rintro (_|⟨a,u⟩) hu he
    · simp at he
    simp only [List.length_cons] at he
    by_cases h : a = i
    · subst a
      rw [column _ _ _ hu.1,ih.2.2 _ hu (by simp;omega),ih.2.2 _ hu.2 (by omega),
        mul_zero,zero_add]
    rw [unchanged i g (a::u) (fun e => h (Option.some.inj e))]
    exact ih.2.2 _ hu (by simp;omega)

end

theorem free_separated (α : Type) : residual (FreeGroup α) = ⊥ := by
  classical
  apply bot_unique
  intro g hg
  obtain ⟨w,p⟩ := blocks g
  have hn := p.leading.2.1
  cases w with
  | nil => cases p; exact Subgroup.one_mem _
  | cons i u =>
    have he := deep_of_mem (Subgroup.mem_iInf.mp hg (i::u).length) (i::u) (by omega)
    simp only [coeff,Pi.sub_apply,Magnus.unit,sub_zero] at he
    exact (hn he).elim

theorem free_injective (α : Type) : Function.Injective (Pro.unit (FreeGroup α)) :=
  (MonoidHom.ker_eq_bot_iff _).mp ((ker_unit _).trans (free_separated _))

theorem equiv_parafree {r : ℕ} (e : G ≃* FreeGroup (Fin r)) : IsParafree G r := by
  refine ⟨bot_unique ?_,Acyclic.stage_equiv e⟩
  intro x hx
  have he : e x ∈ residual (FreeGroup (Fin r)) := by
    apply Subgroup.mem_iInf.mpr
    intro i
    apply quot_eq_one.mp
    exact lowerCentral_le_ker ((quot _ i).comp e.toMonoidHom) (nil_stage _ _)
      (Subgroup.mem_iInf.mp hx i)
  rw [free_separated,Subgroup.mem_bot] at he
  exact e.injective (he.trans (map_one e).symm)

end Parafree.Pro.Homology.Revised.Fibre

end

/-!
## Residual p-finiteness of a free-by-finite-p group
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

variable {G : Type} [Group G] {p : ℕ}

theorem finite_rank [Group.FG G] [IsFreeGroup G] : ∃ r, IsParafree G r := by
  let _ := finite_free_generators G
  let _ := Fintype.ofFinite (IsFreeGroup.Generators G)
  exact ⟨_,equiv_parafree ((IsFreeGroup.toFreeGroup G).trans
    (FreeGroup.freeGroupCongr (Fintype.equivFin _)))⟩

theorem finite_presentation [Group.FG G] [IsFreeGroup G] : Group.IsFinitelyPresented G := by
  let _ := finite_free_generators G
  exact Group.IsFinitelyPresented.equiv (IsFreeGroup.toFreeGroup G).symm

theorem separate (hp : p.Prime) (L : Subgroup G) [L.Normal] {k : ℕ}
    (hi : L.index = p^k) {g : G} (hg : g ∉ L) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q), IsPGroup p Q ∧
      ∃ f : G →* Q, f g ≠ 1 := by
  let _ : L.FiniteIndex := Subgroup.finiteIndex_iff.mpr (hi ▸ pow_ne_zero k hp.ne_zero)
  exact ⟨G ⧸ L,inferInstance,inferInstance,IsPGroup.of_card (L.index_eq_card.symm.trans hi),
    QuotientGroup.mk' L,fun h => hg ((QuotientGroup.eq_one_iff g).mp h)⟩

theorem free_kernel [Group.FG G] (hp : p.Prime) (L : Subgroup G)
    [L.Normal] [IsFreeGroup L] {k : ℕ} (hi : L.index = p^k) :
    ResiduallyP G p := by
  let _ : L.FiniteIndex := Subgroup.finiteIndex_iff.mpr (hi ▸ pow_ne_zero k hp.ne_zero)
  let _ := Subgroup.fg_of_index_ne_zero L
  intro g hg
  by_cases hm : g ∈ L
  · let z : L := ⟨g,hm⟩
    have hz : z ≠ 1 := fun h => hg (congrArg Subtype.val h)
    let _ : Nontrivial L := ⟨z,1,hz⟩
    obtain ⟨r,hr⟩ := finite_rank (G := L)
    have hne : ∃ i, z ∉ pSeries L p i := by
      by_contra! h
      have he := Subgroup.mem_iInf.mpr h
      rw [(hr.residuallyP p hp).iInf_pSeries hp,Subgroup.mem_bot] at he
      exact hz he
    obtain ⟨i,hn⟩ := hne
    obtain ⟨a,ha⟩ := hr.series_index hp i
    let V := (pSeries L p i).map L.subtype
    have ht : V.index = p^(a+k) := by
      unfold V
      rw [Subgroup.index_map_subtype,hi,ha,pow_add]
    refine separate hp V ht ?_
    rintro ⟨u,hu,he⟩
    exact hn ((show u = z from Subtype.ext he) ▸ hu)
  exact separate hp L hi hm

end Parafree.Pro.Homology.Revised.Fibre

end
