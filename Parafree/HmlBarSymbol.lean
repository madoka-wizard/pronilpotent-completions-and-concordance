module

public import Parafree.HmlBarCycles
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Multiplication by a class of degree one for trivial coefficients
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open Pro.Homology
open scoped Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L]
  [AddCommGroup V] {n : ℕ}

abbrev Tr (G L : Type) [Group G] [AddCommGroup L] := Rep.trivial ℤ G L
abbrev Hom (G L : Type) [Group G] [AddCommGroup L] (n : ℕ) := groupHomology (Tr G L) n

theorem act_trivial (t : G) (x : Chains (Tr G L) n) :
    act (Tr G L) t x = x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]
  | single v m => rw [act_single];rfl
  | add x y hx hy => rw [map_add,hx,hy]

theorem trivial_cycle (t : G) (z : cycles (Tr G L) n) :
    bd (Tr G L) n (ins (Tr G L) t n (value _ _ z)) = 0 := by
  rw [ins_cycle _ _ (mul_comm t),act_trivial,sub_self]

def riseZ (t : G) (L : Type) [AddCommGroup L] (n : ℕ) :
    cycles (Tr G L) n →+ cycles (Tr G L) (n+1) where
  toFun z := mk _ _ (trivial_cycle t z)
  map_zero' := by
    apply value_inj (Tr G L) (n+1)
    rw [value_mk,map_zero,map_zero,map_zero]
  map_add' x y := by
    apply value_inj (Tr G L) (n+1)
    rw [value_mk,map_add,map_add,map_add,value_mk,value_mk]

theorem value_riseZ (t : G) (z : cycles (Tr G L) n) :
    value _ _ (riseZ t L n z) = ins (Tr G L) t n (value _ _ z) :=
  value_mk _ _ (trivial_cycle t z)

theorem riseZ_respects (t : G) (z : cycles (Tr G L) n) (hz : cl _ _ z = 0) :
    cl _ _ (riseZ t L n z) = 0 := by
  obtain ⟨x,hx⟩ := (cl_zero _ _).mp hz
  rw [cl_zero,value_riseZ,← hx]
  have h := homotopy (Tr G L) t (mul_comm t) x
  rw [act_trivial,sub_self] at h
  exact ⟨-ins (Tr G L) t _ x,by rw [map_neg,neg_eq_of_add_eq_zero_right h]⟩

def rise (t : G) (L : Type) [AddCommGroup L] (n : ℕ) : Hom G L n →+ Hom G L (n+1) :=
  Coeff.descend (cl _ _) (cl_onto _ _) ((cl _ _).comp (riseZ t L n)) (riseZ_respects t)

theorem rise_cl (t : G) (z : cycles (Tr G L) n) :
    rise t L n (cl _ _ z) = cl _ _ (riseZ t L n z) :=
  Coeff.descend_apply _ _ _ _ _

theorem rise_twice (t : G) (x : Hom G L n) : rise t L _ (rise t L n x) = 0 := by
  obtain ⟨z,rfl⟩ := cl_onto _ _ x
  rw [rise_cl,rise_cl]
  have h : riseZ t L (n+1) (riseZ t L n z) = 0 := by
    apply value_inj (Tr G L) _
    rw [value_riseZ,value_riseZ,ins_square,map_zero]
  rw [h,map_zero]

theorem rise_swap (s t : G) (x : Hom G L n) :
    rise s L _ (rise t L n x) = -rise t L _ (rise s L n x) := by
  obtain ⟨z,rfl⟩ := cl_onto _ _ x
  rw [rise_cl,rise_cl,rise_cl,rise_cl,← map_neg]
  apply congrArg (cl _ _)
  apply value_inj (Tr G L) _
  rw [value_riseZ,value_riseZ,map_neg,value_riseZ,value_riseZ,ins_swap]

end Parafree.Adic.Bar

end

/-!
## Functoriality of the insertion product and the unit
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open Pro.Homology
open scoped Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L]
  [AddCommGroup V] {n : ℕ}

abbrev push (f : G →* H) (L : Type) [AddCommGroup L] (n : ℕ) :
    Hom G L n →+ Hom H L n :=
  onH (N := Tr H L) f (𝟙 (Tr G L)) n

theorem push_comp {K : Type} [CommGroup K] (g : H →* K) (f : G →* H) (x : Hom G L n) :
    push g L n (push f L n x) = push (g.comp f) L n x := by
  have he := groupHomology.map_comp (A := Tr G L) (B := Tr H L) (C := Tr K L)
    f g (𝟙 (Tr G L)) (𝟙 (Tr H L)) n
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he.symm) x

theorem push_id (x : Hom G L n) : push (MonoidHom.id G) L n x = x :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (groupHomology.map_id (A := Tr G L) (n := n))) x

theorem push_rise (f : G →* H) (t : G) (x : Hom G L n) :
    push f L _ (rise t L n x) = rise (f t) L n (push f L n x) := by
  obtain ⟨z,rfl⟩ := cl_onto _ _ x
  rw [rise_cl,push,send_cl (N := Tr H L) f (𝟙 (Tr G L)),push,send_cl (N := Tr H L) f (𝟙 (Tr G L)),rise_cl]
  apply congrArg (cl _ _)
  apply value_inj (Tr H L) _
  rw [← send_value (N := Tr H L) f (𝟙 (Tr G L)),value_riseZ,send_ins (N := Tr H L) f (𝟙 (Tr G L)),send_value (N := Tr H L) f (𝟙 (Tr G L)),value_riseZ]

abbrev seed (G L : Type) [CommGroup G] [AddCommGroup L] : L →+ Hom G L 0 :=
  (H0π (Tr G L)).hom.toAddMonoidHom

theorem seed_bijective (G L : Type) [CommGroup G] [AddCommGroup L] :
    Function.Bijective (seed G L) := by
  let e := H0IsoOfIsTrivial (Tr G L)
  exact ⟨(ModuleCat.mono_iff_injective e.inv).mp inferInstance,
    (ModuleCat.epi_iff_surjective e.inv).mp inferInstance⟩

theorem push_seed (f : G →* H) (l : L) : push f L 0 (seed G L l) = seed H L l :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (H0π_comp_map (A := Tr G L) (B := Tr H L) f (𝟙 (Tr G L)))) l

def start (G : Type) [CommGroup G] (l : L) : cycles (Tr G L) 0 :=
  (cyclesIso₀ (Tr G L)).inv l

theorem start_value (l : L) : value _ _ (start G l) = single default l :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (cyclesIso₀_inv_comp_iCycles (Tr G L))) l

theorem start_class (l : L) : cl _ _ (start G l) = seed G L l := rfl

end Parafree.Adic.Bar

end

/-!
## Classes attached to tuples of an abelian group
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open Pro.Homology
open scoped Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L]
  [AddCommGroup V] {n : ℕ}

theorem bd_pair (a b : G) (x : Chains (Tr G L) 0) :
    bd (Tr G L) 1 (pre _ a (pre _ b x)) =
      pre _ b x - pre _ (a*b) x + pre _ a x := by
  rw [bd_eq,first_pre,act_trivial,rem_pre,fuse_pre,rem_zero,map_neg]
  abel

theorem rise_seed_mul (a b : G) (l : L) :
    rise (a*b) L 0 (seed G L l) = rise a L 0 (seed G L l) + rise b L 0 (seed G L l) := by
  rw [← start_class,rise_cl,rise_cl,rise_cl,← map_add,eq_comm,← sub_eq_zero,
    ← map_sub,cl_zero]
  let x := value _ _ (start G l)
  refine ⟨pre _ a (pre _ b x),?_⟩
  rw [bd_pair,map_sub,map_add,value_riseZ,value_riseZ,value_riseZ,ins_zero,ins_zero,ins_zero]
  unfold x
  abel

/-- The order on the index set fixes the sign convention for the product. -/
def symbol (G L : Type) [CommGroup G] [AddCommGroup L] :
    (n : ℕ) → (Fin n → G) → L →+ Hom G L n
  | 0, _ => seed G L
  | n+1, a => (rise (a 0) L n).comp (symbol G L n (Fin.tail a))

theorem symbol_zero (a : Fin 0 → G) (l : L) : symbol G L 0 a l = seed G L l := rfl

theorem symbol_cons (a : G) (v : Fin n → G) (l : L) :
    symbol G L (n+1) (Fin.cons a v) l = rise a L n (symbol G L n v l) := by
  rw [symbol,Fin.cons_zero,Fin.tail_cons]
  rfl

theorem push_symbol (f : G →* H) (a : Fin n → G) (l : L) :
    push f L n (symbol G L n a l) = symbol H L n (f ∘ a) l := by
  induction n with
  | zero => rw [symbol_zero,symbol_zero,push_seed]
  | succ n ih =>
    rw [symbol,symbol,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,push_rise,ih]
    rfl

theorem rise_mul (a b : G) (v : Fin n → G) (l : L) :
    rise (a*b) L n (symbol G L n v l) =
      rise a L n (symbol G L n v l) + rise b L n (symbol G L n v l) := by
  induction n with
  | zero => exact rise_seed_mul _ _ _
  | succ n ih =>
    rw [symbol,AddMonoidHom.comp_apply,rise_swap (a*b),rise_swap a,rise_swap b,ih,map_add]
    abel

end Parafree.Adic.Bar

end

/-!
## Multilinearity and alternation of bar symbols
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open Pro.Homology
open scoped Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L]
  [AddCommGroup V] {n : ℕ}

theorem rise_repeat (v : Fin n → G) (i : Fin n) (l : L) :
    rise (v i) L n (symbol G L n v l) = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [symbol,AddMonoidHom.comp_apply,rise_twice]
    · rw [symbol,AddMonoidHom.comp_apply,rise_swap]
      change -rise (v 0) L _ (rise (Fin.tail v j) L n (symbol G L n (Fin.tail v) l)) = 0
      rw [ih,map_zero,neg_zero]

theorem symbol_repeat (v : Fin n → G) (i j : Fin n) (h : v i = v j) (hne : i ≠ j) (l : L) :
    symbol G L n v l = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [symbol,AddMonoidHom.comp_apply]
    revert h hne
    refine Fin.cases ?_ (fun a => ?_) i
    · intro he hn
      obtain ⟨b,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm hn)
      rw [he]
      exact rise_repeat (Fin.tail v) b l
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro he _
        rw [← he]
        exact rise_repeat (Fin.tail v) a l
      · intro he hn
        rw [ih (Fin.tail v) a b he (fun e => hn (congrArg Fin.succ e)),map_zero]

theorem symbol_mul (v : Fin n → G) (i : Fin n) (a b : G) (l : L) :
    symbol G L n (Function.update v i (a*b)) l =
      symbol G L n (Function.update v i a) l + symbol G L n (Function.update v i b) l := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [symbol,Function.update_self,Fin.tail_update_zero,AddMonoidHom.comp_apply]
      exact rise_mul _ _ _ _
    · simp only [symbol,Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j)),
        Fin.tail_update_succ,AddMonoidHom.comp_apply]
      rw [ih,map_add]

def at_entry (v : Fin n → G) (i : Fin n) (l : L) :
    Additive G →+ Hom G L n :=
  AddMonoidHom.mk' (fun a : Additive G => symbol G L n (Function.update v i a.toMul) l)
    (fun a b => symbol_mul v i a.toMul b.toMul l)

theorem symbol_zpow (v : Fin n → G) (i : Fin n) (a : G) (z : ℤ) (l : L) :
    symbol G L n (Function.update v i (a^z)) l =
      z • symbol G L n (Function.update v i a) l :=
  map_zsmul (at_entry v i l) z (Additive.ofMul a)

end Parafree.Adic.Bar

end
