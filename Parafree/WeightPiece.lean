module

public import Parafree.WeightBlock
import Lean.Elab.Tactic.Omega

/-!
# Finite support at one degree and comparison on polynomials
-/

@[expose] public section

noncomputable section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} {L : Window P m} {A : Family M.act} {x y : M.D}

namespace Window

variable (L : Window P m) (s : Bool)

open scoped Classical

def Piece (x : M.D) (n : ℤ) (u : M.D) : Prop :=
  Poly M.act (T.N m) (T.H m) u ∧ ∀ g ∈ T.H m,
    P.part s m g u = if (L.w s).val g = n then P.part s m g x else 0

variable {s L} {n : ℤ} {u v : M.D}

theorem Piece.unique (h : L.Piece s x n u) (k : L.Piece s x n v) : u = v :=
  P.poly_ext s (T.le _) h.1 k.1 (fun g hg => (h.2 g hg).trans (k.2 g hg).symm)

theorem Piece.add (hx : x ∈ hull M.act ⊤) (hy : y ∈ hull M.act ⊤)
    (h : L.Piece s x n u) (k : L.Piece s y n v) : L.Piece s (x+y) n (u+v) := by
  refine ⟨h.1.add k.1,fun g hg => ?_⟩
  rw [P.part_add s m g (System.poly_global h.1) (System.poly_global k.1),
    h.2 g hg,k.2 g hg,P.part_add s m g hx hy]
  split <;> simp

variable (L s)

theorem pieces (hx : L.Ready x) (n : ℤ) :
    ∃ F : Finset G, (∀ a ∈ F, a ∈ T.H m ∧ (L.w s).val a = n) ∧
        L.Piece s x n (∑ a ∈ F, P.part s m a x) := by
  let S := {g | g ∈ T.H m ∧ P.part s m g x ≠ 0 ∧ (L.w s).val g = n}
  have hf : Few (T.N m) S := (L.finite_slice s hx n).subset
    (fun g hg => ⟨hg.1,hg.2.1,hg.2.2.le⟩)
  obtain ⟨F,hF,hd,hcov⟩ := hf.reps
  refine ⟨F,fun _ ha => ⟨(hF ha).1,(hF ha).2.2⟩,
    System.poly_sum _ _ (fun t ht => P.part_poly s t (hF ht).1 hx.1),fun g hg => ?_⟩
  by_cases he : ∃ t ∈ F, g*t⁻¹ ∈ T.N m
  · obtain ⟨t,ht,ht'⟩ := he
    have hh := hF ht
    have hv : (L.w s).val g = n := ((L.w s).same hg hh.1 ht').trans hh.2.2
    rw [if_pos hv]
    exact P.sum_hit s s hd hx.1 _ ⟨_,ht,ht'⟩
  rw [P.sum_miss s s hx.1 g he]
  split
  · rename_i hw
    exact (Classical.byContradiction fun hn => he (hcov g ⟨hg,hn,hw⟩)).symm
  rfl

theorem poly_core (hx : Poly M.act (T.N m) ⊤ x) :
    Poly M.act (T.N m) (T.H m) (L.core x) := by
  induction hx with
  | zero => rw [core,L.independent.proj_zero];exact .zero
  | @single a u _ hu =>
    by_cases ha : a ∈ T.H m
    · have h : Poly M.act (T.N m) (T.H m) (u*M.act a) := .single ha hu
      rw [core,L.independent.proj_inside (h.mem_hull (T.le _))]
      exact h
    rw [core,L.independent.proj_single ha (hull_mono (T.le _) hu)]
    exact .zero
  | add h k ih ik =>
    rw [L.core_add (System.poly_global h) (System.poly_global k)]
    exact ih.add ik

theorem piece_term {a : G} (hu : u ∈ hull M.act (T.N m)) (n : ℤ) :
    L.Piece s (u*M.act a) n (L.block s (L.core (u*M.act a)) n) := by
  have hp := hull_mono (σ := M.act) (T.le m) hu
  by_cases ha : a ∈ T.H m
  · rw [core,L.independent.proj_inside (mul_mem hp (in_hull ha)),L.block_term s ha hu]
    refine ⟨?_,fun g hg => ?_⟩
    · split
      · exact .single ha hu
      exact .zero
    by_cases he : a*g⁻¹ ∈ T.N m
    · rw [(L.w s).same ha hg he]
      split <;> simp
    have hz : P.part s m g (u*M.act a) = 0 := by
      rw [P.part_scalar s g (System.act_all _ _) hu,P.part_act,if_neg he,mul_zero]
    split <;> simp only [hz,P.part_zero,ite_self]
  rw [core,L.independent.proj_single ha hp,block_zero]
  refine ⟨.zero,fun g hg => ?_⟩
  have hn : a*g⁻¹ ∉ T.N m :=
    fun h => ha ((T.H m).mul_mem_cancel_right ((T.H m).inv_mem hg) |>.mp (T.le _ h))
  rw [P.part_zero,P.part_scalar s g (System.act_all _ _) hu,P.part_act,if_neg hn,mul_zero,ite_self]

theorem piece_poly (hx : Poly M.act (T.N m) ⊤ x) (n : ℤ) :
    L.Piece s x n (L.block s (L.core x) n) := by
  induction hx with
  | zero =>
    rw [core,L.independent.proj_zero,L.block_zero]
    exact ⟨.zero,fun g _ => by simp⟩
  | single _ ha => exact L.piece_term s ha _
  | add h k ih ik =>
    have h₁ := System.poly_global h
    have h₂ := System.poly_global k
    rw [L.core_add h₁ h₂,L.block_add s n (L.core_mem h₁) (L.core_mem h₂)]
    exact ih.add h₁ h₂ ik

end Window

end Parafree.Fractions
