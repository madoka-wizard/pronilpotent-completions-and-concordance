module

public import Parafree.HmlBarGeneration
public import Parafree.HmlSupport
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Finite stages for classes and for relations between classes
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open Pro.Homology
open scoped Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L]
  [AddCommGroup V] {n : ℕ}

abbrev via (f : G →* H) (L : Type) [AddCommGroup L] (n : ℕ) :
    Chains (Tr G L) n →+ Chains (Tr H L) n :=
  send (N := Tr H L) f (𝟙 (Tr G L)) n

theorem via_bd (f : G →* H) (x : Chains (Tr G L) (n+1)) :
    via f L n (bd _ _ x) = bd _ _ (via f L (n+1) x) :=
  send_bd (N := Tr H L) f (𝟙 (Tr G L)) x

theorem via_comp {K : Type} [CommGroup K] (g : H →* K) (f : G →* H)
    (x : Chains (Tr G L) n) :
    via g L n (via f L n x) = via (g.comp f) L n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | single v m => unfold via
                  rw [send_single (N := Tr H L) f (𝟙 (Tr G L)),
                    send_single (N := Tr K L) g (𝟙 (Tr H L)),
                    send_single (N := Tr K L) (g.comp f) (𝟙 (Tr G L))]
                  rfl
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

theorem via_inj (U : Subgroup G) (L : Type) [AddCommGroup L] (n : ℕ) :
    Function.Injective (via U.subtype L n) :=
  (ModuleCat.mono_iff_injective _).mp
    (chainsMap_f_map_mono (B := Tr G L) U.subtype (𝟙 _) U.subtype_injective n)

theorem local_class (x : Hom G L n) : ∃ U : Subgroup G, U.FG ∧
    ∃ z : Hom U L n, push U.subtype L n z = x := by
  cases n with
  | zero =>
    obtain ⟨l,rfl⟩ := (seed_bijective G L).2 x
    exact ⟨⊥,⟨∅,by simp⟩,seed (⊥ : Subgroup G) L l,push_seed _ _⟩
  | succ n =>
    obtain ⟨z,rfl⟩ := cl_onto _ _ x
    obtain ⟨S,hS⟩ := supported (Tr G L) (n+1) (value _ _ z)
    let U := Subgroup.closure (S : Set G)
    obtain ⟨y,hy⟩ := hS U fun _ h => Subgroup.subset_closure h
    change via U.subtype L (n+1) y = value _ _ z at hy
    have hz : bd (Tr U L) n y = 0 := by
      apply via_inj U L _
      rw [via_bd,hy,bd_zero,map_zero]
    refine ⟨U,⟨S,rfl⟩,cl _ _ (mk _ y hz),?_⟩
    rw [push,send_cl (N := Tr G L) U.subtype (𝟙 (Tr U L))]
    apply congrArg (cl _ _)
    apply value_inj (Tr G L) _
    rw [← send_value (N := Tr G L) U.subtype (𝟙 (Tr U L)),value_mk]
    exact hy

theorem local_relation (U : Subgroup G) (hu : U.FG) (x : Hom U L n)
    (h : push U.subtype L n x = 0) : ∃ V : Subgroup G, V.FG ∧
      ∃ i : U ≤ V, push (Subgroup.inclusion i) L n x = 0 := by
  obtain ⟨z,rfl⟩ := cl_onto _ _ x
  rw [push,send_cl (N := Tr G L) U.subtype (𝟙 (Tr U L)),cl_zero] at h
  obtain ⟨y,hy⟩ := h
  obtain ⟨S,hS⟩ := supported (Tr G L) (n+1) y
  let V := U ⊔ Subgroup.closure (S : Set G)
  have i : U ≤ V := le_sup_left
  obtain ⟨w,hw⟩ := hS V (fun _ h => (show Subgroup.closure (S : Set G) ≤ V from
    le_sup_right) (Subgroup.subset_closure h))
  change via V.subtype L (n+1) w = y at hw
  refine ⟨V,hu.sup ⟨S,rfl⟩,i,?_⟩
  rw [push,send_cl (N := Tr V L) (Subgroup.inclusion i) (𝟙 (Tr U L)),cl_zero]
  refine ⟨w,?_⟩
  apply via_inj V L _
  rw [via_bd,hw,hy,← send_value (N := Tr G L) U.subtype (𝟙 (Tr U L)),
    ← send_value (N := Tr V L) (Subgroup.inclusion i) (𝟙 (Tr U L))]
  exact (via_comp V.subtype (Subgroup.inclusion i) (value _ _ z)).symm

end Parafree.Adic.Bar

end

/-!
## Generation and torsion-freeness in arbitrary rank
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open Pro.Homology
open scoped Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L]
  [AddCommGroup V] {n : ℕ}

theorem generate (h : NoFiniteSubgroups G) (L : Type) [AddCommGroup L] : Generated G L := by
  intro n P hz ha hs x
  obtain ⟨U,hu,z,rfl⟩ := local_class x
  let _ := (Group.fg_iff_subgroup_fg _).mpr hu
  exact generate_fg (h.of_injective _ U.subtype_injective) L n (fun v => P (push U.subtype L n v))
    (by rwa [map_zero]) (fun x y hx hy => by rw [map_add];exact ha _ _ hx hy)
    (fun v l => by rw [push_symbol];exact hs _ _) z

theorem torsion_free (h : NoFiniteSubgroups G) (L : Type) [AddCommGroup L]
    [IsAddTorsionFree L] (n : ℕ) : IsAddTorsionFree (Hom G L n) := by
  constructor
  intro d hd x y he
  change d • x = d • y at he
  obtain ⟨U,hu,z,hz⟩ := local_class (x-y)
  have he' : push U.subtype L n (d • z) = 0 := by
    rw [map_nsmul,hz,smul_sub,he,sub_self]
  obtain ⟨V,hv,i,hi⟩ := local_relation U hu _ he'
  let _ := (Group.fg_iff_subgroup_fg _).mpr hv
  rw [map_nsmul] at hi
  have hh : push (Subgroup.inclusion i) L n z = 0 :=
    cancellation_fg (h.of_injective _ V.subtype_injective) hd (hi.trans (smul_zero d).symm)
  apply sub_eq_zero.mp
  rw [← hz]
  have hw := push_comp V.subtype (Subgroup.inclusion i) z
  rw [hh,map_zero] at hw
  exact hw.symm

theorem shift_zpow (h : NoFiniteSubgroups G) (a : G) (q : ℤ) (x : Hom G L n) :
    rise (a^q) L n x = q • rise a L n x := by
  refine generate h L n (fun y => rise (a^q) L n y = q • rise a L n y)
    (by rw [map_zero,map_zero,zsmul_zero]) (fun _ _ h h' => by rw [map_add,map_add,h,h',zsmul_add]) ?_ x
  intro v l
  have hh := symbol_zpow (Fin.cons a v) 0 a q l
  rw [Fin.update_cons_zero,Fin.update_cons_zero,symbol_cons,symbol_cons] at hh
  exact hh

end Parafree.Adic.Bar

end
