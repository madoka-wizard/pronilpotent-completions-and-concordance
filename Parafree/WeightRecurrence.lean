module

public import Parafree.WeightPiece
import Lean.Elab.Tactic.Omega

/-!
# The same recurrence for a grouped sum and a Laurent coefficient
-/

@[expose] public section

noncomputable section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} {L : Window P m} {A : Family M.act} {x y : M.D}

namespace Window

variable (L : Window P m) (s : Bool)

abbrev c (t : G) := P.part false m t L.f

def recSum (u : ℤ → M.D) (n : ℤ) := ∑ t ∈ L.F, u (n-(L.w s).val t) * L.c t

theorem block_rec (hx : x ∈ hull M.act (T.H m)) (n : ℤ) :
    L.block s (x*L.f) n = L.recSum s (L.block s x) n := by
  calc
    _ = L.block s (x * ∑ t ∈ L.F, L.c t) n :=
      congrArg (fun z => L.block s (x*z) n) L.expansion
    _ = _ := by
      rw [Finset.mul_sum,L.block_sum s _ _ (fun t ht =>
        mul_mem hx ((P.part_poly false t (L.inside ht) L.global).mem_hull (T.le _)))]
      exact Finset.sum_congr rfl fun t ht => L.block_right s (L.inside ht) hx L.global n

theorem rec_piece (hx : L.Ready x) {u : ℤ → M.D} (hu : ∀ n, L.Piece s x n (u n))
    (n : ℤ) : L.Piece s (x*L.f) n (L.recSum s u n) := by
  have hc : ∀ t ∈ L.F, Poly M.act (T.N m) (T.H m) (L.c t) :=
    fun t ht => P.part_poly false t (L.inside ht) L.global
  refine ⟨System.poly_sum _ _ (fun t ht => (hu _).1.mul (hc t ht)),fun g hg => ?_⟩
  rw [recSum,P.part_sum s m g _ _ (fun t ht => System.poly_global ((hu _).1.mul (hc t ht))),
    L.convolution s g hx.1]
  split
  · rename_i hn
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := L.inside ht
    have hl := (T.H m).mul_mem hg ((T.H m).inv_mem ht')
    rw [c,L.coefficient s _ _ (System.poly_global (hu _).1),(hu _).2 _ hl,
      (L.w s).diff hg ht',hn,if_pos rfl]
  rename_i hn
  refine Finset.sum_eq_zero fun t ht => ?_
  have ht' := L.inside ht
  have hl := (T.H m).mul_mem hg ((T.H m).inv_mem ht')
  rw [c,L.coefficient s _ _ (System.poly_global (hu _).1),(hu _).2 _ hl,
    (L.w s).diff hg ht',if_neg (fun e => hn (sub_left_inj.mp e)),zero_mul]

theorem rec_unique {u v : ℤ → M.D} (he : ∀ n, L.recSum s u n = L.recSum s v n)
    (hu : ∃ b, ∀ n < b, u n = 0) (hv : ∃ b, ∀ n < b, v n = 0) : u = v := by
  classical
  obtain ⟨a,ha,ha'⟩ := L.bottom s
  obtain ⟨b,hb⟩ := hu
  obtain ⟨d,hd⟩ := hv
  have claim (k : ℕ) : ∀ j : ℤ, j < min b d + k → u j = v j := by
    induction k with
    | zero =>
      intro j hj
      rw [hb j (by omega),hd j (by omega)]
    | succ k ih =>
      intro j hj
      have hh := he (j + (L.w s).val a)
      unfold recSum at hh
      rw [← Finset.sum_erase_add _ _ ha,← Finset.sum_erase_add L.F
        (fun t => v (j + (L.w s).val a - (L.w s).val t) * L.c t) ha,
        add_sub_cancel_right] at hh
      have hs : ∑ t ∈ L.F.erase a, u (j + (L.w s).val a - (L.w s).val t) * L.c t =
          ∑ t ∈ L.F.erase a, v (j + (L.w s).val a - (L.w s).val t) * L.c t := by
        refine Finset.sum_congr rfl fun t ht => ?_
        obtain ⟨ht',ht''⟩ := Finset.mem_erase.mp ht
        have hlt := (ha' t ht'' ht').2
        rw [ih _ (by omega)]
      rw [hs] at hh
      exact mul_right_cancel₀ (L.nonzero _ ha) (add_left_cancel hh)
  funext n
  exact claim (n-min b d+1).toNat _ (by omega)

theorem block_piece (hx : L.Ready x) (n : ℤ) :
    L.Piece s x n (L.block s (L.core x) n) := by
  have hu : ∀ j, ∃ z, L.Piece s x j z := by
    intro j
    obtain ⟨F,_,hF⟩ := L.pieces s hx j
    exact ⟨_,hF⟩
  choose u hu using hu
  have he (j) : L.recSum s u j = L.recSum s (L.block s (L.core x)) j := by
    rw [← L.block_rec s (L.core_mem hx.1)]
    have hh : L.core (x*L.f) = L.core x * L.f :=
      L.independent.proj_mul_right hx.1 (L.poly.mem_hull (T.le _))
    rw [← hh]
    exact (L.rec_piece s hx hu j).unique (L.piece_poly s hx.2 j)
  obtain ⟨t,ht,ht'⟩ := L.bottom s
  obtain ⟨d,hd⟩ := L.lower s hx (show L.First s t from ⟨ht,ht'⟩)
  have hl : ∀ j < d, u j = 0 := by
    intro j hj
    refine (hu j).unique ⟨.zero,fun g hg => ?_⟩
    rw [P.part_zero]
    split
    · rename_i e
      exact (Classical.byContradiction fun h => (not_le_of_gt hj) (e ▸ hd _ hg h)).symm
    rfl
  have hh := L.rec_unique s he ⟨d,hl⟩ (L.block_below s _)
  rw [← hh]
  exact hu n

end Window

end Parafree.Fractions
