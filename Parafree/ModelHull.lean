module

public import Parafree.GroupOre
public import Parafree.CosetSlices
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Lean.Elab.Tactic.Omega

/-!
# Coset independence in a division ring containing a virtually abelian group algebra
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {p : ℕ}

open MonoidAlgebra


theorem Indicable.subgroup (h : Indicable G) (U : Subgroup G) : Indicable U := by
  intro B hB
  have hn : B.map U.subtype ≠ ⊥ := by
    intro he
    apply hB
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    have hh : U.subtype x ∈ B.map U.subtype := Subgroup.mem_map.mpr ⟨x,hx,rfl⟩
    rw [he,Subgroup.mem_bot] at hh
    exact Subtype.ext hh
  obtain ⟨f,hm,x,hx,hf⟩ := h _ hn
  obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp hx
  exact ⟨fun g => f g.val,fun b hb c hc => hm _ (Subgroup.mem_map.mpr ⟨b,hb,rfl⟩)
    _ (Subgroup.mem_map.mpr ⟨c,hc,rfl⟩),a,ha,hf⟩

theorem VirtAb.subgroup (h : VirtAb G) (U : Subgroup G) : VirtAb U := by
  obtain ⟨A,hf,hm⟩ := h
  exact ⟨A.subgroupOf U,Subgroup.instFiniteIndex_subgroupOf A U,fun _ ha _ hb => Subtype.ext (hm _ ha _ hb)⟩

noncomputable abbrev push (p : ℕ) (f : G →* Q) : GroupRing G p →+* GroupRing Q p :=
  mapDomainRingHom (ZMod p) f

theorem push_reg (f : G →* Q) (g : G) : push p f (regular G p g) = regular Q p (f g) := by
  simp [push,regular]

theorem push_inj (f : G →* Q) (hf : Function.Injective f) : Function.Injective (push p f) :=
  mapDomain_injective hf

variable (p) (H : Subgroup G)

noncomputable def projectTo : GroupRing G p →+ GroupRing H p :=
  comapDomainAddMonoidHom H.subtype H.subtype_injective

theorem projectTo_in (x : GroupRing H p) : projectTo p H (push p H.subtype x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂]
  | single a r => simp [projectTo,push]

theorem projectTo_out (x : GroupRing H p) {g : G} (hg : g ∉ H) :
    projectTo p H (push p H.subtype x * regular G p g) = 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add,add_mul,map_add,h₁,h₂,add_zero]
  | single a r =>
    have hn : H.subtype a * g ∉ Set.range H.subtype := by
      rintro ⟨b,he⟩
      have hh : H.subtype a * g ∈ H := he ▸ b.property
      exact hg ((H.mul_mem_cancel_left a.property).mp hh)
    simp only [projectTo,push,regular,of_apply,mapDomainRingHom_apply,mapDomain_single,
      single_mul_single,comapDomainAddMonoidHom_apply]
    exact comapDomain_single_of_not_mem_range hn _

variable {p}

namespace Model

variable (M : Model G p)

noncomputable abbrev act : G →* M.D := M.ρ.toMonoidHom.comp (regular G p)

noncomputable abbrev on : GroupRing H p →+* M.D := M.ρ.comp (push p H.subtype)

theorem on_inj : Function.Injective (M.on H) :=
  M.faithful.comp (push_inj _ H.subtype_injective)

theorem on_reg (g : H) : M.on H (regular H p g) = M.act g.val := by
  rw [on,RingHom.comp_apply,push_reg]
  rfl

theorem on_mem_hull (hp : p.Prime) (x : GroupRing H p) : M.on H x ∈ hull M.act H := by
  have : NeZero p := ⟨hp.ne_zero⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | single g a =>
    have he : single g a = (a.val : GroupRing H p) * regular H p g := by
      rw [MonoidAlgebra.natCast_def,of_apply,single_mul_single,ZMod.natCast_zmod_val,
        one_mul,mul_one]
    rw [he,map_mul,map_natCast,on_reg]
    exact mul_mem (natCast_mem _ _) (in_hull g.property)

theorem hull_le : hull M.act H ≤ Subfield.closure ((M.on H).range : Set M.D) :=
  Subfield.closure_mono (by
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨regular H p ⟨g,hg⟩,M.on_reg H _⟩)

theorem poly_out {x : M.D} (h : Exterior M.act H (M.on H).range x) :
    ∃ a : GroupRing G p, M.ρ a = x ∧ projectTo p H a = 0 := by
  induction h with
  | zero => exact ⟨0,map_zero _,map_zero _⟩
  | @term x g hx hg =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨_,map_mul M.ρ _ _,projectTo_out p H a hg⟩
  | add _ _ ih ih' =>
    obtain ⟨a,rfl,ha⟩ := ih
    obtain ⟨b,rfl,hb⟩ := ih'
    exact ⟨a+b,map_add _ _ _,by rw [map_add,ha,hb,add_zero]⟩

theorem independent (hp : p.Prime) (hi : Indicable G) (hv : VirtAb G) :
    Independent M.act H := by
  have ho := leftOre_range _ (M.on_inj H)
    (group_left_ore hp (hi.subgroup H) (hv.subgroup H))
  refine independent_of_clearing ho (fun _ hx => ho.clear (M.hull_le H hx)) ?_
  rintro _ ⟨b,rfl⟩ hx
  obtain ⟨a,he,ha⟩ := M.poly_out H hx
  have he' : a = push p H.subtype b := M.faithful he
  rw [he',projectTo_in] at ha
  rw [ha,map_zero]

end Model

end Parafree.Fractions
