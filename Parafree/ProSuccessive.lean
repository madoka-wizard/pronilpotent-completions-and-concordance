module

public import Parafree.ProLayer
public import Parafree.MagnusLevel
import Lean.Elab.Tactic.Omega

/-!
# Successive correction, convergence, and the lower central filtration of the limit
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w

open scoped commutatorElement

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {ι : Type w} {n m : ℕ}

theorem ordered_choices {A : ℕ → Type u} (R : ∀ i, A i → A (i+1) → Prop)
    (a : A 0) (h : ∀ i x, ∃ y, R i x y) :
    ∃ b : ∀ i, A i, b 0 = a ∧ ∀ i, R i (b i) (b (i+1)) := by
  choose f hf using h
  let b := Nat.rec (motive := A) a f
  exact ⟨b,rfl,fun i => hf i (b i)⟩

theorem converge (u : ℕ → G) (h : ∀ i, quot G (n+i) (u i) = quot G (n+i) (u (i+1))) :
    ∃ x : Completion G, ∀ i j, j ≤ n+i → proj G j x = quot G j (u i) := by
  have st (i k j : ℕ) (hik : i ≤ k) (hj : j ≤ n+i) :
      quot G j (u i) = quot G j (u k) := by
    induction k, hik using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact ih.trans (congrArg (down G (show j ≤ n+k by omega)) (h k))
  refine ⟨⟨fun j => quot G j (u j),?_⟩,?_⟩
  · intro j k hj
    exact (st j k j hj (by omega)).symm
  · intro i j hj
    rcases le_total i j with hij | hij
    · exact (st i j j hij hj).symm
    exact st j i j hij (by omega)

theorem Generates.solve (s : List ι) (a : ι → G) (ha : Generates s a)
    {x : Completion G} {u : ι → G}
    (hu : quot G (n+1) (brackets s a u) = proj G (n+1) x) :
    ∃ w : ι → Completion G, (∀ i, proj G n (w i) = quot G n (u i)) ∧
      brackets s (unit G ∘ a) w = x := by
  let A (t : ℕ) := {v : ι → G // quot G (n+t+1) (brackets s a v) = proj G (n+t+1) x}
  let R (t : ℕ) (v : A t) (w : A (t+1)) := ∀ i, quot G (n+t) (v.val i) = quot G (n+t) (w.val i)
  have he (t : ℕ) (v : A t) : ∃ w, R t v w := by
    obtain ⟨c,hc,h⟩ := ha.improve v.property
    refine ⟨⟨fun i => v.val i * c i,by rw [← Nat.add_assoc]; exact h⟩,?_⟩
    intro i
    change _ = quot G (n+t) (v.val i * c i)
    rw [map_mul,quot_eq_one.mpr (hc i),mul_one]
  obtain ⟨b,hb,hb'⟩ := ordered_choices R ⟨u,hu⟩ he
  choose w hw using fun i => converge (n := n) (fun t => (b t).val i) (fun t => hb' t i)
  refine ⟨w,fun i => ?_,coord_ext fun j => ?_⟩
  · rw [hw i 0 n le_rfl,hb]
  · have h : j ≤ n+j+1 := by omega
    rw [brackets_map,show proj G j ∘ w = quot G j ∘ (b j).val from
      funext (fun i => hw i j j (by omega)),
      show proj G j ∘ (unit G ∘ a) = quot G j ∘ a from rfl,← brackets_map,
      ← down_quot h, (b j).property,down_proj]

theorem proj_zero (x : Completion G) : proj G 0 x = 1 := by
  obtain ⟨a,ha⟩ := approx x 0
  rw [ha _ le_rfl]
  exact quot_eq_one.mpr (Subgroup.mem_top _)

theorem Generates.proj_ker {s : List ι} {a : ι → G} (ha : Generates s a) (n : ℕ) :
    (proj G n).ker = lowerCentral (Completion G) n := by
  refine le_antisymm ?_ (lowerCentral_le_ker _ (nil_stage _ _))
  induction n with
  | zero => exact le_top
  | succ n ih =>
    intro x hx
    have hu : quot G (n+1) (brackets s a (fun _ => 1)) = proj G (n+1) x := by
      rw [brackets_one,map_one,show proj G (n+1) x = 1 from hx]
    obtain ⟨w,hw,rfl⟩ := ha.solve s a hu
    exact brackets_layer _ _ _ (fun i => ih ((hw i).trans (map_one _)))

theorem fg_proj_ker (G : Type u) [Group G] [Group.FG G] (n : ℕ) :
    (proj G n).ker = lowerCentral (Completion G) n := by
  obtain ⟨S,hs,hf⟩ := (Group.fg_iff (G := G)).mp inferInstance
  have ha : Generates hf.toFinset.toList (id : G → G) := by
    refine ⟨Finset.nodup_toList _,?_⟩
    simpa using hs
  exact ha.proj_ker n

theorem separated (G : Type u) [Group G] :
    (⨅ n, lowerCentral (Completion G) n) = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  refine coord_ext fun i => ?_
  rw [map_one]
  exact lowerCentral_le_ker (proj G i) (nil_stage G i) (Subgroup.mem_iInf.mp hx i)

theorem finite_rank_parafree (r : ℕ) : IsParafree (Completion (Magnus.F r)) r := by
  refine ⟨separated _,fun n => ⟨?_⟩⟩
  exact (QuotientGroup.quotientMulEquivOfEq (fg_proj_ker (Magnus.F r) n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (proj _ _) (proj_surjective _ _))

end Parafree.Pro
