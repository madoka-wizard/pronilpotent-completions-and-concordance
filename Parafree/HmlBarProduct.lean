module

public import Parafree.HmlBarLine
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Identifying the homology of the shift module with the kernel homology
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Delta Finsupp groupHomology
open scoped Classical

variable {G : Type} [CommGroup G] {χ : G →* Multiplicative ℤ} (s : Splitting χ)
  (L : Type) [AddCommGroup L] {n : ℕ}

def oneOrbit : SystemOfReps G (Pos χ) Unit (fun _ => χ.ker) where
  point _ := ⟨0⟩
  code _ := ()
  move x := s.t ^ x.z
  hit x := by
    apply Pos.ext
    change (χ (s.t ^ x.z)).toAdd + 0 = _
    rw [map_zpow,toAdd_zpow,s.ht,zsmul_eq_mul,Int.cast_id,mul_one,add_zero]
  at_point _ i := Subsingleton.elim _ _
  stab i := by
    apply SetLike.ext
    intro g
    change g ∈ χ.ker ↔ g ∈ MulAction.stabilizer G (⟨0⟩ : Pos χ)
    rw [MonoidHom.mem_ker,MulAction.mem_stabilizer_iff]
    change χ g = 1 ↔ (⟨(χ g).toAdd + 0⟩ : Pos χ) = ⟨0⟩
    rw [add_zero]
    exact ⟨fun h => by rw [h];rfl,fun h => Multiplicative.toAdd.injective
      (congrArg Pos.z h)⟩

abbrev fromKer (n : ℕ) : Hom χ.ker L n →+ groupHomology (Shift χ L) n :=
  ((oneOrbit s).corner (Tr G L) n ()).hom.toAddMonoidHom

abbrev dropH (χ : G →* Multiplicative ℤ) (L : Type) [AddCommGroup L] (n : ℕ) :
    groupHomology (Shift χ L) n →+ Hom G L n :=
  ((groupHomology.functor ℤ G n).map (drop χ L)).hom.toAddMonoidHom

theorem single_unit [DecidableEq Unit] {E : Unit → Type} [∀ i, AddCommGroup (E i)] :
    Function.Bijective (DFinsupp.single (β := E) ()) := by
  constructor
  · intro x y he
    have hh := congrArg (fun w : Π₀ i, E i => w ()) he
    simp only [DFinsupp.single_eq_same] at hh
    exact hh
  · intro w
    refine ⟨w (),DFinsupp.ext (fun i => ?_)⟩
    cases i
    exact DFinsupp.single_eq_same

theorem fromKer_bijective (n : ℕ) : Function.Bijective (fromKer s L n) := by
  let _ : DecidableEq Unit := fun i j => Classical.propDecidable (i=j)
  let B := oneOrbit s
  let E := fun i : Unit => ↥(family (fun _ => χ.ker) (Tr G L) n i)
  have he : ⇑(fromKer s L n) = B.forward (Tr G L) n ∘ (DFinsupp.single (β := E) ()) := by
    funext x
    exact (combine_one (B.corner (Tr G L) n) () x).symm
  rw [he]
  exact (B.shapiro _ _).comp single_unit

theorem drop_fromKer (x : Hom χ.ker L n) :
    dropH χ L n (fromKer s L n x) = push χ.ker.subtype L n x :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((oneOrbit s).augment_corner (Tr G L) n ())) x

end Parafree.Adic.Bar

end

/-!
## Connecting morphism on inserted cycles
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Delta Finsupp groupHomology
open scoped Classical

variable {G : Type} [CommGroup G] {χ : G →* Multiplicative ℤ} (s : Splitting χ)
  (L : Type) [AddCommGroup L] {n : ℕ}

abbrev connect (n : ℕ) : Hom G L (n+1) →+ groupHomology (Shift χ L) n :=
  (groupHomology.δ (line_exact s L) (n+1) n rfl).hom.toAddMonoidHom

theorem connect_cl (z : cycles (Shift χ L) n) :
    connect s L n (rise s.t L n (dropH χ L n (cl _ _ z))) = cl _ _ z := by
  let R := Shift χ L
  let T := Tr G L
  let v := value R n z
  let y := ins R s.t n v
  let u := onZ (N := T) (MonoidHom.id G) (drop χ L) n z
  let w := riseZ s.t L n u
  have he : dropH χ L n (cl _ _ z) = cl T n u :=
    send_cl (N := T) (MonoidHom.id G) (drop χ L) z
  rw [he,rise_cl]
  have hw : bd T n (value T (n+1) w) = 0 := bd_zero _ _
  have hy : (chainsMap (MonoidHom.id G) (lineSeq s L).g).f (n+1) y = value T (n+1) w := by
    change send (N := T) (MonoidHom.id G) (drop χ L) (n+1) (ins R s.t n (value R n z)) = _
    rw [send_ins (N := T) (MonoidHom.id G) (drop χ L),send_value (N := T) (MonoidHom.id G) (drop χ L)]
    exact (value_riseZ s.t u).symm
  have hx : Finsupp.mapRange.linearMap (lineSeq s L).f.hom.toLinearMap v =
      (inhomogeneousChains (lineSeq s L).X₂).d (n+1) n y := by
    rw [inhomogeneousChains.d_def,← chainsMap_id_f_hom_eq_mapRange]
    change send (N := R) (MonoidHom.id G) (subtract R s.t) n v =
      bd R n (ins R s.t n (value R n z))
    rw [difference R s.t _ (subtract_eval R s.t),ins_cycle _ _ (mul_comm s.t)]
  have hw' : (inhomogeneousChains (lineSeq s L).X₃).d (n+1) n (value T (n+1) w) = 0 := by
    rw [inhomogeneousChains.d_def]
    exact hw
  have h := groupHomology.δ_apply (line_exact s L) (i := n+1) (j := n) rfl
    (value T (n+1) w) hw' y hy v hx
  have h₁ : cyclesMk (A := T) (n+1) n (by simp) (value T (n+1) w) hw' = w :=
    value_inj T _ (iCycles_mk (A := T) (n := n) (by simp) _ hw')
  have h₂ : cyclesMkOfCompEqD (line_exact s L) hx = z :=
    by
      apply value_inj R n
      unfold cyclesMkOfCompEqD value
      exact iCycles_mk rfl v _
  erw [h₁,h₂] at h
  exact h

theorem connect_rise (x : Hom χ.ker L n) :
    connect s L n (rise s.t L n (push χ.ker.subtype L n x)) = fromKer s L n x := by
  rw [← drop_fromKer s L x]
  obtain ⟨z,hz⟩ := cl_onto _ _ (fromKer s L n x)
  rw [← hz,connect_cl]

end Parafree.Adic.Bar

end

/-!
## Splitting off an infinite cyclic factor in all positive degrees
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Delta Finsupp groupHomology
open scoped Classical

variable {G : Type} [CommGroup G] {χ : G →* Multiplicative ℤ} (s : Splitting χ)
  (L : Type) [AddCommGroup L] {n : ℕ}

theorem connect_push (x : Hom χ.ker L (n+1)) :
    connect s L n (push χ.ker.subtype L (n+1) x) = 0 := by
  rw [← drop_fromKer s L x]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (mapShortComplex₃ (line_exact s L) (i := n+1) (j := n) rfl).zero)
    (fromKer s L _ x)

theorem ker_connect (x : Hom G L (n+1)) (h : connect s L n x = 0) :
    ∃ y : Hom χ.ker L (n+1), push χ.ker.subtype L _ y = x := by
  obtain ⟨z,hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (mapShortComplex₃_exact (line_exact s L) (i := n+1) (j := n) rfl) x h
  obtain ⟨y,hy⟩ := (fromKer_bijective s L (n+1)).2 z
  exact ⟨y,(drop_fromKer s L y).symm.trans ((congrArg (dropH χ L _) hy).trans hz)⟩

def join (n : ℕ) : Hom χ.ker L (n+1) × Hom χ.ker L n →+ Hom G L (n+1) :=
  (push χ.ker.subtype L (n+1)).comp (AddMonoidHom.fst _ _) +
    ((rise s.t L n).comp (push χ.ker.subtype L n)).comp (AddMonoidHom.snd _ _)

theorem join_eval (a : Hom χ.ker L (n+1)) (b : Hom χ.ker L n) :
    join s L n (a,b) =
      push χ.ker.subtype L (n+1) a + rise s.t L n (push χ.ker.subtype L n b) := rfl

theorem join_bijective (n : ℕ) : Function.Bijective (join s L n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ h
    rw [join_eval] at h
    have hh := congrArg (connect s L n) h
    rw [map_add,connect_push,connect_rise,zero_add,map_zero] at hh
    have hy := (fromKer_bijective s L n).1 (hh.trans (map_zero _).symm)
    subst y
    rw [map_zero,map_zero,add_zero] at h
    have he := congrArg (push (retract s) L (n+1)) h
    rw [push_comp,retract_id,push_id,map_zero] at he
    exact Prod.ext he rfl
  · intro z
    obtain ⟨b,hb⟩ := (fromKer_bijective s L n).2 (connect s L n z)
    obtain ⟨a,ha⟩ := ker_connect s L (z - rise s.t L n (push χ.ker.subtype L n b))
      (by rw [map_sub,connect_rise,hb,sub_self])
    exact ⟨(a,b),by rw [join_eval,ha,sub_add_cancel]⟩

end Parafree.Adic.Bar

end
