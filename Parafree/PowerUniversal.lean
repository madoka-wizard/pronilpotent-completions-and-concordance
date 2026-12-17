module

public import Parafree.SplitHNN
import Lean.Elab.Tactic.Omega

/-!
# The HNN universal property from finite compatible intervals
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {χ : G →* Multiplicative ℤ} {s : Splitting χ} {U : Subgroup χ.ker}
    {X : Type u} [Group X] {f : χ.ker → X} {a d : X} {m : ℕ} {Y : Finset χ.ker}
    {D₀ : Subgroup χ.ker}

variable [IsFreeGroup χ.ker] {V : Subgroup χ.ker}

theorem power_universal (hr : ResiduallyP χ.ker 2)
    (hu : U.FG) (hd : D₀ ≤ U) (hy : Generates U (step (action s) U) Y)
    (hm : Optimum (action s) D₀ Y.card) (hpos : 0 < m) (hs : Seed s U)
    (hf : Law (band (action s) U m) f)
    (ha : ∀ x ∈ U, f ((action s ^ m) x) = a * f x * a⁻¹) :
    ∃ k : cyclicCover χ m →* X, k (s.liftPower m) = a ∧
      ∀ b, k (baseMap s U m b) = f b.val := by
  let R (x : cyclicCover χ m) (d : X) :=
    Balanced (action s ^ m) (band (action s) U m) f a χ.ker.subtype (s.t ^ m) x.val d
  have ht (x : χ.ker) : χ.ker.subtype ((action s ^ m) x) =
      s.t^m * χ.ker.subtype x * (s.t^m)⁻¹ := action_pow s m x
  have hbase (b : band (action s) U m) : R (baseMap s U m b) (f b.val) :=
    .base b.property
  have hletter : R (s.liftPower m) a := .letter
  have hmul {x y : cyclicCover χ m} {b c : X} (hx : R x b) (hy' : R y c) :
      R (x*y) (b*c) := Balanced.mul ht hx hy'
  have hone : R 1 1 := .one
  have uniq {x : cyclicCover χ m} {b c : X} (hx : R x b) (hy' : R x c) : b = c := by
    have hh := Balanced.mul ht hx (Balanced.inv hy')
    rw [mul_inv_cancel] at hh
    exact mul_inv_eq_one.mp (power_identity hr hu hd hy hm hpos hf ha hh)
  let J : Subgroup (cyclicCover χ m) :=
    { carrier := {x | ∃ b, R x b}
      one_mem' := ⟨1,hone⟩
      mul_mem' := by
        rintro x y ⟨b,hb⟩ ⟨c,hc⟩
        exact ⟨b*c,hmul hb hc⟩
      inv_mem' := by
        rintro x ⟨b,hb⟩
        exact ⟨b⁻¹,Balanced.inv hb⟩ }
  have htop : J = ⊤ := hs.covers hpos J ⟨_,hletter⟩ (fun b => ⟨_,hbase b⟩)
  have he (x : cyclicCover χ m) : ∃ b, R x b := show x ∈ J from
    htop.symm ▸ (Subgroup.mem_top x)
  choose k hk using he
  let K : cyclicCover χ m →* X :=
    { toFun := k
      map_one' := uniq (hk _) hone
      map_mul' := fun x y => uniq (hk _) (hmul (hk x) (hk y)) }
  exact ⟨K,uniq (hk _) hletter,fun b => uniq (hk _) (hbase b)⟩

end Parafree.Coherence
