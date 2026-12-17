module

public import Parafree.ProTests
public import Parafree.ProSuccessive
import Lean.Elab.Tactic.Omega

/-!
# Low ranks and normal generation of the pronilpotent completion
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology

open scoped commutatorElement

universe u v

variable {G : Type u} [Group G]

theorem nil_bijective [Group.IsNilpotent G] : Function.Bijective (unit G) := by
  obtain ⟨f,hf,he⟩ := extend_nil (MonoidHom.id G)
  have hl : Function.LeftInverse f (unit G) := he
  refine ⟨hl.injective,fun x => ⟨f x,coord_ext fun n => ?_⟩⟩
  have hh : (quot G n).comp f = proj G n :=
    (hf.comp (quot G n)).ext ⟨n,le_rfl⟩ fun z => congrArg (quot G n) (hl z)
  exact DFunLike.congr_fun hh x

theorem low_rank (α : Type u) [Subsingleton α] :
    Function.Bijective (unit (FreeGroup α)) := by
  cases isEmpty_or_nonempty α with
  | inl h => exact nil_bijective
  | inr h =>
    let _ := Classical.inhabited_of_nonempty h
    let _ : Unique α := ⟨‹Inhabited α›,fun _ => Subsingleton.elim _ _⟩
    have hn : Group.IsNilpotent (FreeGroup α) :=
      ⟨1,Subgroup.upperCentralSeries_one_eq_top_iff.mpr inferInstance⟩
    exact nil_bijective

variable {D : Type v} [Group D]

/-- Every homomorphism trivial on the image of the original group is trivial. -/
theorem generated [Group.FG G] (k : Completion G →* D) (hk : ∀ a, k (unit G a) = 1)
    (x : Completion G) : k x = 1 := by
  classical
  obtain ⟨S,hs,hf⟩ := (Group.fg_iff (G := G)).mp inferInstance
  let s := hf.toFinset.toList
  have ha : Generates s (id : G → G) := by
    refine ⟨Finset.nodup_toList _,?_⟩
    simpa [s] using hs
  obtain ⟨b,hb⟩ := approx x 1
  let y := x * (unit G b)⁻¹
  have h : quot G (0+1) (brackets s id (fun _ => 1)) = proj G (0+1) y := by
    rw [brackets_one,map_one]
    change 1 = proj G 1 (x * (unit G b)⁻¹)
    rw [map_mul,map_inv,proj_unit,hb _ le_rfl,mul_inv_cancel]
  obtain ⟨w,_,hw⟩ := ha.solve s id h
  have ht (t : List G) : k (brackets t (unit G ∘ id) w) = 1 := by
    induction t with
    | nil => exact map_one _
    | cons a t ih =>
      rw [brackets_cons,map_mul,ih,mul_one,commutatorElement_def]
      simp only [Function.comp_apply,id_eq,map_mul,map_inv,hk,one_mul,inv_one,mul_one,mul_inv_cancel]
  have hy : k y = 1 := hw ▸ ht s
  simpa only [y,map_mul,map_inv,hk,inv_one,mul_one] using hy

theorem normal_generation (G : Type u) [Group G] [Group.FG G] :
    Subgroup.normalClosure (Set.range (unit G)) = ⊤ := by
  let N := Subgroup.normalClosure (Set.range (unit G))
  let k := QuotientGroup.mk' N
  refine top_unique fun x _ => (QuotientGroup.eq_one_iff x).mp (generated k ?_ x)
  exact fun a => (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨a,rfl⟩)

end Parafree.Pro.Homology
