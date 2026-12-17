module

public import Parafree.HmlBarHomotopy
public import Parafree.HmlChange
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Cycles, boundaries and homology classes in all degrees
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open scoped Classical

variable {G H : Type} [Group G] [Group H] {n : ℕ} (M : Rep.{0} ℤ G)

abbrev value (n : ℕ) : cycles M n →+ Chains M n :=
  (iCycles M n).hom.toAddMonoidHom

abbrev cl (n : ℕ) : cycles M n →+ groupHomology M n :=
  (π M n).hom.toAddMonoidHom

theorem value_inj (n : ℕ) : Function.Injective (value M n) :=
  (ModuleCat.mono_iff_injective (iCycles M n)).mp inferInstance

theorem cl_onto (n : ℕ) : Function.Surjective (cl M n) :=
  fun x => groupHomology_induction_on x fun y => ⟨y,rfl⟩

theorem bd_zero (z : cycles M (n+1)) : bd M n (value M (n+1) z) = 0 := by
  change inhomogeneousChains.d M n (iCycles M (n+1) z) = 0
  rw [← inhomogeneousChains.d_def,← ModuleCat.comp_apply]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((inhomogeneousChains M).iCycles_d (n+1) n)) z

def mk (x : Chains M (n+1)) (h : bd M n x = 0) : cycles M (n+1) :=
  cyclesMk _ n (by simp) x (by rw [inhomogeneousChains.d_def];exact h)

theorem value_mk (x : Chains M (n+1)) (h : bd M n x = 0) :
    value M (n+1) (mk M x h) = x := iCycles_mk (n := n) (by simp) x (by rw [inhomogeneousChains.d_def];exact h)

abbrev boundary (n : ℕ) : Chains M (n+1) →+ cycles M n :=
  (toCycles M (n+1) n).hom.toAddMonoidHom

theorem value_boundary (x : Chains M (n+1)) :
    value M n (boundary M n x) = bd M n x := by
  change iCycles M n (toCycles M (n+1) n x) = inhomogeneousChains.d M n x
  rw [← inhomogeneousChains.d_def,← ModuleCat.comp_apply]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((inhomogeneousChains M).toCycles_i (n+1) n)) x

theorem cl_boundary (x : Chains M (n+1)) : cl M n (boundary M n x) = 0 :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((inhomogeneousChains M).toCycles_comp_homologyπ (n+1) n)) x

theorem cl_zero (z : cycles M n) : cl M n z = 0 ↔
    ∃ x : Chains M (n+1), bd M n x = value M n z := by
  constructor
  · intro h
    let K := inhomogeneousChains M
    let S := ShortComplex.mk _ _ (K.toCycles_comp_homologyπ (n+1) n)
    have hs : S.Exact :=
      ShortComplex.exact_of_g_is_cokernel S (K.homologyIsCokernel (n+1) n (by simp))
    obtain ⟨x,hx⟩ := (ShortComplex.moduleCat_exact_iff S).mp hs z h
    exact ⟨x,(value_boundary M x).symm.trans (congrArg (value M n) hx)⟩
  · rintro ⟨x,hx⟩
    have he := value_inj M n ((value_boundary M x).trans hx)
    exact he ▸ cl_boundary M x

theorem ins_cycle (t : G) (ht : ∀ a : G, t*a = a*t) (z : cycles M n) :
    bd M n (ins M t n (value M n z)) = act M t (value M n z) - value M n z := by
  cases n with
  | zero => exact homotopy_zero _ _ _
  | succ n =>
    have hh := homotopy M t ht (value M (n+1) z)
    rwa [bd_zero,map_zero,add_zero] at hh

end Parafree.Adic.Bar

end

/-!
## Naturality for changes of the group and the coefficient module
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open scoped Classical

variable {G H : Type} [Group G] [Group H] {n : ℕ} {M : Rep.{0} ℤ G} {N : Rep.{0} ℤ H}
variable (f : G →* H) (u : M ⟶ Rep.res f N)

abbrev send (n : ℕ) : Chains M n →+ Chains N n :=
  ((chainsMap (B := N) f u).f n).hom.toAddMonoidHom

abbrev onZ (n : ℕ) : cycles M n →+ cycles N n :=
  (cyclesMap (B := N) f u n).hom.toAddMonoidHom

abbrev onH (n : ℕ) : groupHomology M n →+ groupHomology N n :=
  (groupHomology.map (B := N) f u n).hom.toAddMonoidHom

theorem send_single (x : Fin n → G) (m : M) :
    send f u n (single x m) = single (f ∘ x) (u.hom m) :=
  chainsMap_f_single (B := N) f u n x m

theorem send_value (z : cycles M n) :
    send f u n (value M n z) = value N n (onZ f u n z) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.cyclesMap_i (chainsMap (B := N) f u) n).symm) z

theorem send_cl (z : cycles M n) :
    onH f u n (cl M n z) = cl N n (onZ f u n z) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (π_map (B := N) f u n)) z

theorem send_bd (x : Chains M (n+1)) :
    send f u n (bd M n x) = bd N n (send f u (n+1) x) := by
  have he := ((chainsMap (B := N) f u).comm (n+1) n).symm
  rw [inhomogeneousChains.d_def,inhomogeneousChains.d_def] at he
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) x

theorem send_pre (a : G) (x : Chains M n) :
    send f u (n+1) (pre M a x) = pre N (f a) (send f u n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | single v m =>
    rw [pre_single,send_single,send_single,pre_single]
    have he : f ∘ Fin.cons a v = Fin.cons (f a) (f ∘ v) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [he]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

theorem send_ins (t : G) (x : Chains M n) :
    send f u (n+1) (ins M t n x) = ins N (f t) n (send f u n x) := by
  induction n with
  | zero => rw [ins_zero,ins_zero,send_pre]
  | succ n ih =>
    refine cons_ind M (P := fun x => send f u (n+2) (ins M t (n+1) x) =
      ins N (f t) (n+1) (send f u (n+1) x)) (by simp)
      (fun _ _ h h' => by rw [map_add,map_add,map_add,map_add,h,h']) ?_ x
    intro a y
    rw [ins_pre,map_sub,send_pre,send_pre,send_pre,ih,ins_pre]

end Parafree.Adic.Bar

end

/-!
## An invertible difference of central actions annihilates homology
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open scoped Classical

variable {G H : Type} [Group G] [Group H] {n : ℕ} (M : Rep.{0} ℤ G)

variable (t : G) (r : M ⟶ M) (hr : ∀ m : M, r.hom m = M.ρ t⁻¹ m - m)
include hr

theorem difference (x : Chains M n) :
    send (N := M) (MonoidHom.id G) r n x = act M t x - x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | single v m =>
    rw [send_single,hr,act_single,single_sub]
    rfl
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy];abel

theorem central_zero (ht : ∀ g : G, t*g = g*t) (n : ℕ) :
    (groupHomology.functor ℤ G n).map r = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := cl_onto M n x
  change onH (N := M) (MonoidHom.id G) r n (cl M n z) = 0
  rw [send_cl,cl_zero]
  exact ⟨ins M t n (value M n z),by rw [ins_cycle M t ht,← send_value,
    difference M t r hr]⟩

theorem central_vanish (ht : ∀ g : G, t*g = g*t)
    (hi : Function.Bijective r.hom) (n : ℕ) :
    IsZero (groupHomology M n) := by
  have hm := (Rep.mono_iff_injective r).mpr hi.1
  have he := (Rep.epi_iff_surjective r).mpr hi.2
  have hh : IsIso r := isIso_of_mono_of_epi r
  let f := (groupHomology.functor ℤ G n).map r
  have hz : f = 0 := central_zero M t r hr ht n
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y =>
    (ModuleCat.mono_iff_injective f).mp inferInstance (by rw [hz];rfl)⟩

end Parafree.Adic.Bar

end
