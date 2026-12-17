module

public import Parafree.HmlGeometricEpi

/-!
# The exact nilpotent residual of a geometric free quotient
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Revised Orr

namespace CircleLink

variable {m : ℕ} {G B : Type} [Group G] [Group B]

theorem map_residual (f : G →* B) {x : G} (h : x ∈ Revised.residual G) : f x ∈ Revised.residual B :=
  Subgroup.mem_iInf.mpr fun n => lower_map f n (Subgroup.mem_iInf.mp h n)

variable (j : FreeGroup (Fin m) →* G) (hj : Acyclic.Full j)
    (u : G →* FreeGroup (Fin m)) (hu : Function.Surjective u)

include hj hu in
theorem free_kernel : u.ker = Revised.residual G := by
  obtain ⟨t,ht,h⟩ := full_section j hj u hu
  apply le_antisymm
  · intro x hx
    apply Subgroup.mem_iInf.mpr
    intro n
    have he := h.agree (f := MonoidHom.id _) (g := t.comp u)
      (fun a => by rw [MonoidHom.comp_apply,ht]; rfl) n x
    simpa only [MonoidHom.id_apply,MonoidHom.comp_apply,show u x = 1 from hx,
      map_one,inv_one,mul_one] using he
  intro x hx
  have he := map_residual u hx
  rw [Fibre.free_separated,Subgroup.mem_bot] at he
  exact he

include hj hu in
theorem free_stages : Stages u := by
  obtain ⟨t,ht,h⟩ := full_section j hj u hu
  intro n
  have hi : Function.LeftInverse (onStage u n) (onStage t n) := by
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral (FreeGroup (Fin m)) n) x
    change quot _ n (u (t a)) = quot _ n a
    rw [ht]
  have hs := h.quotients ((unit _).comp u) (fun a => by rw [MonoidHom.comp_apply,ht]) n
  exact ⟨fun x y he => by
    obtain ⟨a,rfl⟩ := hs.2 x
    obtain ⟨b,rfl⟩ := hs.2 y
    rw [hi a,hi b] at he
    rw [he],hi.surjective⟩

end CircleLink

end Parafree.Pro.Homology.Transport

end

