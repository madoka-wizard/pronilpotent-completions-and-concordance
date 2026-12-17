module

public import Parafree.MagnusLevel
import Lean.Elab.Tactic.Omega

/-!
# Cyclic centralizers in a parafree group

The leading word at level 2n of a fixed element of depth n also leads
for every nonidentity element commuting with it. Its coefficient
restricts to an injective homomorphism of the centralizer into ℤ.
-/

@[expose] public section

namespace Parafree

universe u

open Magnus

variable {G : Type u} [Group G] {r n : ℕ} {x : G}

theorem IsParafree.cyclic_centralizers (h : IsParafree G r) (x : G) (hx : x ≠ 1) :
    IsCyclic (Subgroup.centralizer ({x} : Set G)) := by
  obtain ⟨n,hn⟩ := exists_depth h hx
  obtain ⟨E⟩ := level_nonempty h (n+n)
  obtain ⟨a,ha,hl⟩ := E.leads (by omega) hn
  let C := Subgroup.centralizer ({x} : Set G)
  have hc (y : C) : x * y.val = y.val * x :=
    (Subgroup.mem_centralizer_singleton_iff.mp y.property).symm
  have he (y : C) (hy : y.val ≠ 1) : Leads (E.lift y.val) a := by
    obtain ⟨m,hm⟩ := exists_depth h hy
    have hm' := depth_eq_of_comm h hn hm (hc y)
    obtain ⟨b,hb,hb'⟩ := E.leads (by omega) hm
    rw [E.word_eq hl hb' (by omega) (hc y)]
    exact hb'
  have hd (y : C) : Deep (E.lift y.val) n := by
    by_cases hy : y.val = 1
    · rw [hy]
      exact fun w hw => E.coeff_one_lift (by omega)
    exact (he y hy).deep.mono ha.ge
  let f : C →* Multiplicative ℤ :=
    { toFun := fun y => Multiplicative.ofAdd (coeff (E.lift y.val) a)
      map_one' := congrArg Multiplicative.ofAdd (E.coeff_one_lift (w := a) (by omega))
      map_mul' := fun y z => by
        change Multiplicative.ofAdd (coeff (E.lift (y.val * z.val)) a) =
          Multiplicative.ofAdd (coeff (E.lift y.val) a + coeff (E.lift z.val) a)
        have := hn.pos
        rw [E.coeff_mul_lift (by omega : a.length ≤ n+n),
          coeff_mul_of_deep _ _ (hd y) (hd z) _ (by omega)] }
  apply isCyclic_of_injective f
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro y hy
  have hzero : coeff (E.lift y.val) a = 0 := congrArg Multiplicative.toAdd
    (MonoidHom.mem_ker.mp hy)
  exact Subgroup.mem_bot.mpr (Subtype.ext (Classical.byContradiction fun hy' =>
    (he y hy').nonzero hzero))

end Parafree
