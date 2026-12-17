module

public import Parafree.MagnusLevel
public import Parafree.PSeries
import Lean.Elab.Tactic.Omega

/-!
# Magnus coefficients modulo a prime power along the mod-p derived series

Once all shorter coefficients vanish, each next coefficient becomes a
character. The entire family of such characters vanishes simultaneously
at a later level because the target cyclic p-group is fixed.
-/

@[expose] public section

namespace Parafree.Magnus

universe u

variable {α G : Type u} [Group G] {p r t j n N m : ℕ}

theorem conv_mod_zero {f g : Series α} {w : List α}
    (h : ∀ a b, a ++ b = w → (f a : ZMod m) * (g b : ZMod m) = 0) :
    (conv f g w : ZMod m) = 0 := by
  induction w generalizing f with
  | nil => rw [conv,Int.cast_mul,h [] [] rfl]
  | cons c w ih =>
    rw [conv,Int.cast_add,Int.cast_mul,h [] _ rfl,zero_add]
    exact ih fun a b ha => h (c :: a) b (congrArg (List.cons c) ha)

theorem pSeries_restrict {x : pSeries G p t} (hx : x.val ∈ pSeries G p (t+j)) :
    x ∈ pSeries (pSeries G p t) p j := by
  induction j generalizing x with
  | zero => exact Subgroup.mem_top _
  | succ j ih =>
    rw [← Nat.add_assoc, pSeries, mem_pStep] at hx
    obtain ⟨hy,hf⟩ := hx
    rw [pSeries,mem_pStep]
    refine ⟨ih hy,fun f => ?_⟩
    let V := pSeries (pSeries G p t) p j
    let inc := Subgroup.inclusion (pSeries_antitone G p (Nat.le_add_right t j))
    let σ : pSeries G p (t+j) →* V := inc.codRestrict V (fun y => ih y.property)
    exact hf (f.comp σ)

theorem pSeries_kill (hp : p.Prime) (k : ℕ) :
    ∃ j, ∀ (t : ℕ) (f : pSeries G p t →* Cp (p^k)) (x : pSeries G p t),
      x.val ∈ pSeries G p (t+j) → f x = 1 := by
  let _ : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hQ : IsPGroup p (Cp (p^k)) :=
    IsPGroup.of_card (n := k) ((Nat.card_congr Multiplicative.toAdd).trans
      (Nat.card_zmod (p^k)))
  obtain ⟨j,hj⟩ := pSeries_terminates hp hQ
  refine ⟨j,fun t f x hx => ?_⟩
  have h : f x ∈ pSeries (Cp (p^k)) p j :=
    pSeries_functorial p f j (pSeries_restrict hx)
  rwa [hj,Subgroup.mem_bot] at h

variable (E : Level G r N)

def Vanishes (m t n p : ℕ) : Prop :=
  ∀ x ∈ pSeries G p t, ∀ w : List (Fin r), w.length ≤ n →
    (coeff (E.lift x) w : ZMod m) = 0

theorem Vanishes.coeff_add (h : Vanishes E m t n p) (x y : pSeries G p t)
    {w : List (Fin r)} (hw : w.length ≤ n+1) (hN : w.length ≤ N) :
    (coeff (E.lift (x.val*y.val)) w : ZMod m) =
      (coeff (E.lift x.val) w : ZMod m) + (coeff (E.lift y.val) w : ZMod m) := by
  rw [E.coeff_mul_lift hN, coeff_mul, Pi.add_apply, Pi.add_apply,
    Int.cast_add, Int.cast_add, conv_mod_zero,add_zero]
  intro a b he
  rcases eq_or_ne b [] with rfl | hb
  · simp
  have e := congrArg List.length he
  rw [List.length_append] at e
  have := List.length_pos_iff.mpr hb
  rw [h _ x.property a (by omega),zero_mul]

noncomputable def Vanishes.character (h : Vanishes E m t n p)
    (w : List (Fin r)) (hw : w.length ≤ n+1) (hN : w.length ≤ N) :
    pSeries G p t →* Cp m where
  toFun x := Multiplicative.ofAdd (coeff (E.lift x.val) w : ZMod m)
  map_one' := by
    change Multiplicative.ofAdd (coeff (E.lift 1) w : ZMod m) = 1
    rw [E.coeff_one_lift hN, Int.cast_zero]
    rfl
  map_mul' x y := congrArg Multiplicative.ofAdd (h.coeff_add E x y hw hN)

theorem Level.vanishes (hp : p.Prime) (k : ℕ) (hn : n ≤ N) :
    ∃ t, Vanishes E (p^k) t n p := by
  obtain ⟨j,hj⟩ := pSeries_kill (G := G) hp k
  induction n with
  | zero =>
    refine ⟨0,fun _ _ w hw => ?_⟩
    have e : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [e]
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (by omega)
    refine ⟨t+j,fun x hx w hw => ?_⟩
    let y : pSeries G p t := ⟨x, pSeries_antitone G p (Nat.le_add_right t j) hx⟩
    exact congrArg Multiplicative.toAdd
      (hj t (ht.character E w hw (hw.trans hn)) y hx)

end Parafree.Magnus
