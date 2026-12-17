module

public import Parafree.HmlAdicRigid
public import Parafree.HmlAdicFree
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The conjugation action on maximal nontrivial abelian subgroups
-/

noncomputable section

namespace Parafree.Adic

open MulAction

variable {F G : Type} [Group F] [Group G] {e : G →* F}

@[ext] structure Point (G : Type) [Group G] where
  group : Subgroup G
  maximal : MaximalAbelian group
  nonzero : group ≠ ⊥

namespace Point

def move (g : G) (C : Point G) : Point G where
  group := C.group.map (MulAut.conj g).toMonoidHom
  maximal := by
    constructor
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact (C.maximal.1 _ hx _ hy).map _
    · intro H hh hH
      let f := (MulAut.conj g).toMonoidHom
      have hl : H.comap f ≤ C.group := by
        apply C.maximal.2
        · exact Subgroup.map_le_iff_le_comap.mp hh
        · intro x hx y hy
          apply (MulAut.conj g).injective
          rw [map_mul,map_mul]
          exact hH _ hx _ hy
      intro y hy
      rw [Subgroup.mem_map_equiv]
      apply hl
      rw [Subgroup.mem_comap]
      exact (MulEquiv.apply_symm_apply (MulAut.conj g) y).symm ▸ hy
  nonzero := fun h => C.nonzero (Subgroup.map_injective (f := (MulAut.conj g).toMonoidHom)
    (MulAut.conj g).injective (h.trans (Subgroup.map_bot _).symm))

theorem mem_move {C : Point G} {x g : G} :
    x ∈ (move g C).group ↔ g⁻¹*x*g ∈ C.group := by
  rw [move,Subgroup.mem_map_equiv,MulAut.conj_symm_apply]

instance : MulAction G (Point G) where
  smul := move
  one_smul C := by
    apply Point.ext
    apply SetLike.ext
    intro x
    change x ∈ (move 1 C).group ↔ _
    simp [mem_move]
  mul_smul g h C := by
    apply Point.ext
    apply SetLike.ext
    intro x
    change x ∈ (move (g*h) C).group ↔ x ∈ (move g (move h C)).group
    rw [mem_move,mem_move,mem_move]
    simp [mul_assoc]

theorem mem_move_iff {C : Point G} {x g : G} :
    x ∈ (g • C).group ↔ g⁻¹*x*g ∈ C.group := mem_move

theorem mem_conjugate {C : Point G} {x : G} (g : G) (h : x ∈ C.group) :
    g*x*g⁻¹ ∈ (g • C).group := Subgroup.mem_map.mpr ⟨_,h,rfl⟩

def moved (g : G) (C : Point G) : C.group ≃* (g • C).group :=
  C.group.equivMapOfInjective _ (MulAut.conj g).injective

theorem stabilizer_eq (h : Rigid G) (C : Point G) : stabilizer G C = C.group := by
  apply SetLike.ext
  intro g
  rw [mem_stabilizer_iff]
  constructor
  · intro he
    obtain ⟨x,hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp C.nonzero
    exact h.malnormal C.maximal (x := x.val) (fun h => hx (Subtype.ext h))
      x.property (by simpa only [he] using mem_conjugate g x.property)
  · intro hg
    apply Point.ext
    apply SetLike.ext
    intro x
    rw [mem_move_iff]
    constructor
    · intro hm
      simpa [mul_assoc] using C.group.mul_mem (C.group.mul_mem hg hm) (C.group.inv_mem hg)
    · exact fun h => C.group.mul_mem (C.group.mul_mem (C.group.inv_mem hg) h) hg

end Point

end Parafree.Adic

end

/-!
## Restricting centralizers to an abstract subgroup
-/

noncomputable section

namespace Parafree.Adic

open MulAction

variable {F G : Type} [Group F] [Group G] {e : G →* F}

theorem Rigid.pull (h : Rigid F) (he : Function.Injective e) {C : Point F}
    {x : G} (hx : x ≠ 1) (hm : e x ∈ C.group) : C.group.comap e = cent x := by
  rw [h.eq_cent C.maximal (fun h => hx (he (h.trans (map_one _).symm))) hm]
  apply SetLike.ext
  intro y
  rw [Subgroup.mem_comap,mem_cent,mem_cent]
  exact ⟨fun h => he (by rw [map_mul,map_mul,h.eq]),fun h => h.map _⟩

theorem nonzero_of_noncyclic {A : Subgroup G} (hn : ¬ IsCyclic A) : A ≠ ⊥ := by
  intro he
  subst A
  exact hn isCyclic_of_subsingleton

theorem Rigid.restrict_maximal (h : Rigid F) (hG : Rigid G) (he : Function.Injective e)
    (C : Point F) (hn : C.group.comap e ≠ ⊥) : MaximalAbelian (C.group.comap e) := by
  obtain ⟨x,hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hn
  have hx' : x.val ≠ 1 := fun h => hx (Subtype.ext h)
  exact (h.pull (C := C) he hx' x.property).symm ▸ hG.maximal hx'

theorem Rigid.pull_unique (h : Rigid F) (he : Function.Injective e) {C D : Point F}
    {x : G} (hx : x ≠ 1) (hc : e x ∈ C.group) (hd : e x ∈ D.group) : C = D := by
  exact Point.ext (h.unique C.maximal D.maximal
    (fun h => hx (he (h.trans (map_one _).symm))) hc hd)

theorem Rigid.extend (h : Rigid F) (hG : Rigid G) (he : Function.Injective e)
    (A : Point G) : ∃ C : Point F, C.group.comap e = A.group := by
  obtain ⟨x,hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp A.nonzero
  have hx' : x.val ≠ 1 := fun h => hx (Subtype.ext h)
  have he' : e x.val ≠ 1 := fun h => hx' (he (h.trans (map_one _).symm))
  let C : Point F := ⟨cent (e x.val),h.maximal he',fun h =>
    he' (Subgroup.mem_bot.mp (h ▸ mem_self _))⟩
  exact ⟨C,(h.pull (C := C) he hx' (mem_self _)).trans (hG.eq_cent A.maximal hx' x.property).symm⟩

theorem pull_move (g : G) (C : Point F) :
    (e g • C).group.comap e = (C.group.comap e).map (MulAut.conj g).toMonoidHom := by
  apply SetLike.ext
  intro x
  rw [Subgroup.mem_comap,Point.mem_move_iff,Subgroup.mem_map_equiv,MulAut.conj_symm_apply,
    Subgroup.mem_comap,map_mul,map_mul,map_inv]

/-- The noncyclic maximal abelian subgroups. -/
abbrev Large (G : Type) [Group G] := {A : Point G // ¬ IsCyclic A.group}

/-- Those ambient centralizers whose intersection with G is noncyclic. -/
abbrev Active (e : G →* F) := {C : Point F // ¬ IsCyclic (C.group.comap e)}

instance : MulAction G (Large G) where
  smul g A := ⟨g • A.val,fun h => A.property ((Point.moved g A.val).isCyclic.mpr h)⟩
  one_smul A := Subtype.ext (one_smul G A.val)
  mul_smul g h A := Subtype.ext (mul_smul g h A.val)

theorem pull_move_noncyclic {C : Point F} (g : G)
    (h : ¬ IsCyclic (C.group.comap e)) : ¬ IsCyclic ((e g • C).group.comap e) := by
  rw [pull_move]
  exact fun hc => h (((C.group.comap e).equivMapOfInjective
    (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).isCyclic.mpr hc)

instance : MulAction G (Active e) where
  smul g C := ⟨e g • C.val,pull_move_noncyclic g C.property⟩
  one_smul C := Subtype.ext (by change e 1 • C.val = _;rw [map_one,one_smul])
  mul_smul g h C := Subtype.ext (by
    change e (g*h) • C.val = e g • e h • C.val
    rw [map_mul,mul_smul])

end Parafree.Adic

end

/-!
## The equivariant bijection (16) and its stabilizers
-/

noncomputable section

namespace Parafree.Adic

open MulAction

variable {F G : Type} [Group F] [Group G] {e : G →* F}

theorem formula16 (h : Rigid F) (hG : Rigid G) (he : Function.Injective e) :
    ∃ b : Active e ≃ Large G,
      (∀ C, (b C).val.group = C.val.group.comap e) ∧
      (∀ (g : G) C, b (g • C) = g • b C) := by
  let f (C : Active e) : Large G :=
    ⟨⟨C.val.group.comap e,
      h.restrict_maximal hG he _ (nonzero_of_noncyclic C.property),
      nonzero_of_noncyclic C.property⟩,C.property⟩
  have hi : Function.Injective f := by
    intro C D hcd
    obtain ⟨x,hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (f C).val.nonzero
    have hu : x.val ∈ (f D).val.group := hcd ▸ x.property
    exact Subtype.ext (h.pull_unique he (x := x.val) (fun h => hx (Subtype.ext h))
      x.property hu)
  have hs : Function.Surjective f := by
    intro A
    obtain ⟨C,hC⟩ := h.extend hG he A.val
    exact ⟨⟨C,by rw [hC];exact A.property⟩,Subtype.ext (Point.ext hC)⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun _ => rfl,
    fun g C => Subtype.ext (Point.ext (pull_move g C.val))⟩

abbrev Space (F : Type) [Group F] := Point F ⊕ F

instance : MulAction F (Space F) where
  smul g := Sum.map (fun x => g • x) (g * ·)
  one_smul x := by
    cases x with
    | inl c => exact congrArg Sum.inl (one_smul F c)
    | inr x => exact congrArg Sum.inr (one_mul x)
  mul_smul g k x := by
    cases x with
    | inl c => exact congrArg Sum.inl (mul_smul g k c)
    | inr x => exact congrArg Sum.inr (mul_assoc g k x)

theorem point_fixed_iff (h : Rigid F) (C : Point F) (g : F) :
    g • (Sum.inl C : Space F) = Sum.inl C ↔ g ∈ C.group := by
  change Sum.inl (g • C) = (Sum.inl C : Space F) ↔ _
  rw [Sum.inl.injEq,← mem_stabilizer_iff,Point.stabilizer_eq h]

theorem free_fixed_iff (x g : F) :
    g • (Sum.inr x : Space F) = Sum.inr x ↔ g = 1 := by
  change Sum.inr (g*x) = (Sum.inr x : Space F) ↔ _
  rw [Sum.inr.injEq,mul_eq_right]

theorem subgroup_stab (h : Rigid F) (U : Subgroup F) (C : Point F) :
    stabilizer U (Sum.inl C : Space F) = C.group.subgroupOf U := by
  apply SetLike.ext
  intro g
  exact (mem_stabilizer_iff.trans (point_fixed_iff h C g.val))

theorem subgroup_free (U : Subgroup F) (x : F) :
    stabilizer U (Sum.inr x : Space F) = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  exact fun g h => Subtype.ext ((free_fixed_iff x g.val).mp (mem_stabilizer_iff.mp h))

theorem Limit.formula16 {α : Type} {p : ℕ} (hp : p.Prime) (U : Subgroup (Limit.Free α p)) :
    ∃ b : Active U.subtype ≃ Large U,
      (∀ C, (b C).val.group = stabilizer U (Sum.inl C.val : Space (Limit.Free α p))) ∧
      (∀ (g : U) C, b (g • C) = g • b C) := by
  have h := rigid (e := MonoidHom.id (Limit.Free α p)) Function.injective_id hp
  obtain ⟨b,hb,hm⟩ := Adic.formula16 h (rigid U.subtype_injective hp) U.subtype_injective
  exact ⟨b,fun C => (hb C).trans (subgroup_stab h U C.val).symm,hm⟩

end Parafree.Adic

end
