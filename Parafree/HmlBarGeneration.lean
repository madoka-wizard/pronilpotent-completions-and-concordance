module

public import Parafree.HmlBarProduct
public import Parafree.RationalKernel
public import Parafree.HmlBarSymbol
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Finite rank induction for torsion-free abelian groups
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open Pro.Homology
open scoped Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L]
  [AddCommGroup V] {n : ℕ}

abbrev Rank (G : Type) [CommGroup G] (d : ℕ) := G ≃* Multiplicative (Fin d → ℤ)

theorem finite_rank [Group.FG G] (h : NoFiniteSubgroups G) : ∃ d : ℕ, Nonempty (Rank G d) := by
  have hc : commutator G = ⊥ := (commutator_eq_bot_iff _).mpr inferInstance
  have ht : rationalKernel G = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
      ((mem_rationalKernel_iff_torsion x).mp hx)
    rw [← ab_pow,ab_eq_zero_iff,hc,Subgroup.mem_bot] at he
    have hf := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,he⟩
    let _ : Finite (Subgroup.zpowers x) := hf.finite_zpowers.to_subtype
    exact Subgroup.zpowers_eq_bot.mp (h _ inferInstance)
  obtain ⟨d,I,hI,m,hm,⟨E⟩⟩ := ab_decomposition (G := G)
  let _ : ∀ i, NeZero (m i) := fun i => ⟨hm i⟩
  exact ⟨d,⟨MulEquiv.ofBijective (freeProjection E)
    ⟨(MonoidHom.ker_eq_bot_iff _).mp ((freeProjection_ker E).trans ht),freeProjection_surjective E⟩⟩⟩

theorem peel {d : ℕ} (e : Rank G (d+1)) :
    ∃ χ : G →* Multiplicative ℤ, Nonempty (Splitting χ) ∧ Nonempty (Rank χ.ker d) := by
  let χ : G →* Multiplicative ℤ :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd ((e g).toAdd 0)) (fun x y => by rw [map_mul];rfl)
  let v (k : ℤ) (w : Fin d → ℤ) := e.symm (Multiplicative.ofAdd (Fin.cons k w))
  have hv (k : ℤ) (w : Fin d → ℤ) : (e (v k w)).toAdd = Fin.cons k w :=
    congrArg Multiplicative.toAdd (e.apply_symm_apply _)
  have hχ (k : ℤ) (w : Fin d → ℤ) : (χ (v k w)).toAdd = k :=
    congrFun (hv k w) 0
  let ψ : χ.ker →* Multiplicative (Fin d → ℤ) :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (Fin.tail (e g.val).toAdd))
      (fun x y => by rw [Subgroup.coe_mul,map_mul];rfl)
  refine ⟨χ,⟨⟨v 1 0,hχ 1 0⟩⟩,⟨MulEquiv.ofBijective ψ ⟨?_,?_⟩⟩⟩
  · intro x y he
    apply Subtype.ext
    apply e.injective
    apply Multiplicative.toAdd.injective
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact congrArg Multiplicative.toAdd
        ((MonoidHom.mem_ker.mp x.property).trans (MonoidHom.mem_ker.mp y.property).symm)
    · exact congrFun (congrArg Multiplicative.toAdd he) i
  · intro w
    refine ⟨⟨v 0 w.toAdd,Multiplicative.toAdd.injective (hχ 0 _)⟩,
      Multiplicative.toAdd.injective ?_⟩
    change Fin.tail (e (v 0 w.toAdd)).toAdd = w.toAdd
    rw [hv,Fin.tail_cons]

theorem rank_induction (P : ∀ (C : Type) [CommGroup C], Prop)
    (base : ∀ (C : Type) [CommGroup C] [Subsingleton C], P C)
    (step : ∀ (C : Type) [CommGroup C] {χ : C →* Multiplicative ℤ},
      Splitting χ → P χ.ker → P C) [Group.FG G] (h : NoFiniteSubgroups G) : P G := by
  obtain ⟨d,⟨e⟩⟩ := finite_rank h
  clear h
  suffices hh : ∀ (C : Type) [CommGroup C], Rank C d → P C from hh G e
  clear e
  induction d with
  | zero =>
    intro C hC e
    let _ := e.injective.subsingleton
    exact base C
  | succ d ih =>
    intro C hC e
    obtain ⟨χ,⟨s⟩,⟨w⟩⟩ := peel e
    exact step C s (ih _ w)

end Parafree.Adic.Bar

end

/-!
## Generation by symbols and torsion-freeness in finite rank
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Finsupp groupHomology
open Pro.Homology
open scoped Classical

variable {G H L V : Type} [CommGroup G] [CommGroup H] [AddCommGroup L]
  [AddCommGroup V] {n : ℕ}

def Generated (G L : Type) [CommGroup G] [AddCommGroup L] :=
  ∀ (n : ℕ) (P : Hom G L n → Prop), P 0 →
    (∀ x y, P x → P y → P (x+y)) → (∀ v l, P (symbol G L n v l)) → ∀ x, P x

theorem generate_zero (P : Hom G L 0 → Prop) (h : ∀ v l, P (symbol G L 0 v l)) (x : Hom G L 0) :
    P x := by
  obtain ⟨l,rfl⟩ := (seed_bijective G L).2 x
  exact h default l

theorem generate_step {χ : G →* Multiplicative ℤ} (s : Splitting χ)
    (ih : Generated χ.ker L) : Generated G L := by
  intro n P hz ha hs x
  cases n with
  | zero => exact generate_zero _ hs _
  | succ n =>
    obtain ⟨⟨a,b⟩,rfl⟩ := (join_bijective s L n).2 x
    rw [join_eval]
    apply ha
    · exact ih (n+1) (fun y => P (push χ.ker.subtype L (n+1) y))
        (by rwa [map_zero]) (fun x y hx hy => by rw [map_add];exact ha _ _ hx hy)
        (fun v l => by rw [push_symbol];exact hs _ _) a
    · exact ih n (fun y => P (rise s.t L n (push χ.ker.subtype L n y)))
        (by rwa [map_zero,map_zero]) (fun x y hx hy => by rw [map_add,map_add];exact ha _ _ hx hy)
        (fun v l => by rw [push_symbol,← symbol_cons];exact hs _ _) b

theorem generate_fg [Group.FG G] (h : NoFiniteSubgroups G) (L : Type) [AddCommGroup L] :
    Generated G L := by
  apply rank_induction (fun C _ => Generated C L) _ (fun _ _ _ => generate_step) h
  intro C hC hsub n P hz ha hs x
  cases n with
  | zero => exact generate_zero _ hs _
  | succ n =>
    have hh := ModuleCat.subsingleton_of_isZero
      (isZero_groupHomology_succ_of_subsingleton (Tr C L) n)
    rwa [hh.elim x 0]

theorem cancellation_fg [Group.FG G] (h : NoFiniteSubgroups G)
    [IsAddTorsionFree L] {d : ℕ} (hd : d ≠ 0) :
    Function.Injective (fun x : Hom G L n => d • x) := by
  suffices hh : ∀ n : ℕ, Function.Injective (fun x : Hom G L n => d • x) from hh n
  apply rank_induction (fun C _ => ∀ n : ℕ, Function.Injective (fun x : Hom C L n => d • x)) _ _ h
  · intro C hC hsub m x y he
    cases m with
    | zero =>
      obtain ⟨a,rfl⟩ := (seed_bijective C L).2 x
      obtain ⟨b,rfl⟩ := (seed_bijective C L).2 y
      apply congrArg (seed C L)
      apply IsAddTorsionFree.nsmul_right_injective hd
      exact (seed_bijective C L).1 (by rw [map_nsmul,map_nsmul];exact he)
    | succ m => exact (ModuleCat.subsingleton_of_isZero
        (isZero_groupHomology_succ_of_subsingleton (Tr C L) m)).elim _ _
  · intro C hC χ s ih m x y he
    cases m with
    | zero =>
      obtain ⟨a,rfl⟩ := (seed_bijective C L).2 x
      obtain ⟨b,rfl⟩ := (seed_bijective C L).2 y
      apply congrArg (seed C L)
      apply IsAddTorsionFree.nsmul_right_injective hd
      exact (seed_bijective C L).1 (by rw [map_nsmul,map_nsmul];exact he)
    | succ m =>
      obtain ⟨a,rfl⟩ := (join_bijective s L m).2 x
      obtain ⟨b,rfl⟩ := (join_bijective s L m).2 y
      have hh : d • a = d • b :=
        (join_bijective s L m).1 (by rw [map_nsmul,map_nsmul];exact he)
      exact congrArg (join s L m) (Prod.ext (ih (m+1) (congrArg Prod.fst hh))
        (ih m (congrArg Prod.snd hh)))

end Parafree.Adic.Bar

end
