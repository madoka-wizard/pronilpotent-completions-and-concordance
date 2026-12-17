module

public import Parafree.TowerQuotients
public import Parafree.MagnusResidual
import Lean.Elab.Tactic.Omega

/-!
# Residual p-finiteness of the abelian-by-finite stages
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G]


variable {p : ℕ}

namespace Tower

variable (T : Tower G) (hp : p.Prime)

theorem p_map (hi : ∀ i, IsPGroup p (G ⧸ T.H i)) (hp : p.Prime)
    (i : ℕ) {x : G} (hx : x ∉ T.N (i+1)) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q), IsPGroup p Q ∧
        ∃ f : G →* Q, T.N (i+1) ≤ f.ker ∧ f x ≠ 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let U := T.H i
  have hn : T.N (i+1) ≤ U := (T.antitone (Nat.le_succ i)).trans (T.le _)
  by_cases hu : x ∈ U
  · have hd : T.deg i x ≠ 0 := fun h => hx ((T.ker i _ hu).mp h)
    obtain ⟨n,hng⟩ := Function.ne_iff.mp hd
    have hex : ∃ k : ℕ, (T.deg i x n : ZMod (p^k)) ≠ 0 := by
      by_contra! h
      exact hng (int_zero_of_prime_power_cast hp h)
    obtain ⟨k,hk⟩ := hex
    let _ := NeZero.mk (pow_ne_zero k hp.ne_zero)
    let φ : U →* Cp (p^k) :=
      { toFun := fun g => Multiplicative.ofAdd (T.deg i g.val n : ZMod (p^k))
        map_one' := by simp [T.deg_one]
        map_mul' := fun g h => by
          change Multiplicative.ofAdd (T.deg i (g.val*h.val) n : ZMod (p^k)) = _
          rw [T.product i _ g.property _ h.property,Pi.add_apply,Int.cast_add]
          rfl }
    have ht : IsPGroup p (Cp (p^k)) := IsPGroup.of_card
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _))
    let s := Wreath.Transversal.choose U
    refine ⟨_,inferInstance,inferInstance,Wreath.isPGroup ht (hi i),s.induce φ 1,?_,?_⟩
    · intro y hy
      have he : QuotientGroup.mk' U y = 1 := (QuotientGroup.eq_one_iff _).mpr (hn hy)
      apply MonoidHom.mem_ker.mpr
      refine RegularWreathProduct.ext ?_ he
      funext t
      have hs : (s.loop y t).val ∈ T.N (i+1) := by
        simp only [Wreath.Transversal.loop,he,inv_one,one_mul]
        simpa using (T.core_normal _).conj_mem y hy (s.rep t)⁻¹
      have hv : φ (s.loop y t) = 1 := by
        change Multiplicative.ofAdd (T.deg i _ n : ZMod (p^k)) = 1
        rw [(T.ker i _ (s.loop y t).property).mpr hs]
        simp
      simp [hv]
    intro he
    have he' := congrArg (fun z : Cp (p^k) ≀ᵣ (G ⧸ U) => (z.left 1).toAdd) he
    have hl : s.loop x 1 = ⟨x,hu⟩ := s.loop_subgroup ⟨x,hu⟩
    exact hk (by simpa [hl,φ] using he')
  refine ⟨_,inferInstance,inferInstance,hi i,QuotientGroup.mk' U,?_,?_⟩
  · rwa [QuotientGroup.ker_mk']
  exact fun h => hu ((QuotientGroup.eq_one_iff _).mp h)

theorem residual (hp : p.Prime) (hi : ∀ i, IsPGroup p (G ⧸ T.H i)) (i : ℕ) :
    ResiduallyP (G ⧸ T.N i) p := by
  intro g hg
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (T.N i) g
  have hx : x ∉ T.N i := fun h => hg ((QuotientGroup.eq_one_iff _).mpr h)
  cases i with
  | zero => exact False.elim (hx (by rw [T.start]; exact Subgroup.mem_top _))
  | succ i =>
    obtain ⟨Q,hQ,hf,hq,f,hn,he⟩ := T.p_map hi hp i hx
    exact ⟨Q,hQ,hf,hq,QuotientGroup.lift _ f hn,he⟩

end Tower

end Parafree.Fractions
