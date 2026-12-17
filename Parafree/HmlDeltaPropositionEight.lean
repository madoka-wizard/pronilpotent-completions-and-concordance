module

public import Parafree.HmlDeltaPermutation
public import Parafree.HmlDeltaPart
public import Parafree.HmlDeltaDescent
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Proposition 8.2 for subgroups of a free pro-p group
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits MulAction Fractions

variable {G F X : Type} [Group G] [Group F] [MulAction G X] {e : G →* F} {p : ℕ}

set_option maxHeartbeats 650000 in
theorem pd [Group.FG G] [Tests F] [FreeTests p F] (hp : p.Prime) (he : Function.Injective e) :
    HasProjectiveDimensionLT (Rep.res e (D F (Space F))) 2 := by
  have h := rigid (e := MonoidHom.id F) Function.injective_id hp
  have hG := rigid he hp
  obtain ⟨B⟩ := live_marked e h hG he
  have h₁ := marked_bound (X := (live e).Basis) hp he B
  have h₂ := perm_bound (X := (live e).rest.Basis) hG.tf (rest_cyclic e h)
  rw [restrict (Space F) e]
  exact from_part (G := G) (X := Ambient e) (live e) h₁ h₂

theorem proposition82 {α : Type} {p : ℕ} (hp : p.Prime) (G : Subgroup (Limit.Free α p))
    [Group.FG G] :
    HasProjectiveDimensionLT (Rep.res G.subtype (D (Limit.Free α p) (Space (Limit.Free α p)))) 2 :=
  pd hp G.subtype_injective

end Parafree.Adic.Delta

end
