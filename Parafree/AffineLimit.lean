module

public import Parafree.AffineInduction
import Lean.Elab.Tactic.Omega

/-!
# Compatible sections along a countable exhaustion
-/

@[expose] public section

namespace Parafree.Almost

universe u v w z b
open MulAction

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {F : Type b} [Group F] {π : F →* G} {K : Type u} [Group K] {q : K →* G}

variable {I : Type w} [MulAction G I] {Z : Type z} {W : World G V I Z}
  {H : Subgroup G} {C : ActionLift π V}


structure Stage (W : World G V I Z) (C : ActionLift π V) where
  group : Subgroup G
  fg : group.FG
  suitable : W.Suitable group
  lift : group →* F
  solves : C.Solves group.subtype lift

namespace Stage

def Below (A B : Stage W C) : Prop :=
  A.group ≤ B.group ∧ ∀ g (ha : g ∈ A.group) (hb : g ∈ B.group),
    B.lift ⟨g,hb⟩ = A.lift ⟨g,ha⟩

theorem Below.refl (A : Stage W C) : A.Below A :=
  ⟨le_rfl,fun _ _ _ => rfl⟩

theorem Below.trans {A B D : Stage W C} (h : A.Below B) (k : B.Below D) :
    A.Below D :=
  ⟨h.1.trans k.1,fun g ha hd => (k.2 g (h.1 ha) hd).trans (h.2 g ha _)⟩

theorem enlarge [Finite Z] (A : Stage W C)
    (hf : NoFiniteSubgroups G) (hr : ResiduallyP G 2) (hπ : Function.Surjective π)
    (g : G) : ∃ B : Stage W C, A.Below B ∧ g ∈ B.group := by
  classical
  have hfg : (Subgroup.closure ({g} : Set G)).FG :=
    ⟨{g},by simp⟩
  obtain ⟨U,hu,hfg',hs⟩ := W.suitable_exists (A.fg.sup hfg)
  have hle : A.group ≤ U := le_sup_left.trans hu
  let _ : Group.FG U := (Group.fg_iff_subgroup_fg _).mpr hfg'
  obtain ⟨σ,hσ,he⟩ := extend_fg W C hf hr hπ _ U U.subtype
    U.subtype_injective rfl (by rw [Subgroup.subtype_range]; exact hle)
      A.suitable A.solves
  refine ⟨⟨U,hfg',hs,σ,hσ⟩,⟨hle,fun x ha hb => he ⟨x,hb⟩ ha⟩,?_⟩
  have hsub : Subgroup.closure ({g} : Set G) ≤ U := le_sup_right.trans hu
  exact hsub (Subgroup.subset_closure (Set.mem_singleton g))

theorem exhaust [Finite Z] [Countable G] (W : World G V I Z) (C : ActionLift π V)
    (hf : NoFiniteSubgroups G) (hr : ResiduallyP G 2) (hπ : Function.Surjective π) :
    ∃ S : ℕ → Stage W C, (∀ i j, i ≤ j → (S i).Below (S j)) ∧
      ∀ g, ∃ i, g ∈ (S i).group := by
  obtain ⟨enum,henum⟩ := exists_surjective_nat G
  choose grow hg using fun (A : Stage W C) g => A.enlarge hf hr hπ g
  let start : Stage W C := ⟨⊥,Subgroup.FG.bot,W.suitable_bot,1,solves_bot C⟩
  let S : ℕ → Stage W C := Nat.rec start (fun i A => grow A (enum i))
  refine ⟨S,?_,?_⟩
  · intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Below.refl _
    | succ j _ ih => exact ih.trans (hg (S j) (enum j)).1
  intro g
  obtain ⟨i,rfl⟩ := henum g
  exact ⟨i+1,(hg (S i) (enum i)).2⟩

theorem split [Finite Z] [Countable G] (W : World G V I Z) (C : ActionLift π V)
    (hf : NoFiniteSubgroups G) (hr : ResiduallyP G 2) (hπ : Function.Surjective π) :
    ∃ σ : G →* F, ∀ g, π (σ g) = g := by
  obtain ⟨S,hs,h⟩ := exhaust W C hf hr hπ
  choose idx hi using h
  let f (g : G) := (S (idx g)).lift ⟨g,hi g⟩
  have he (g : G) (n : ℕ) (hn : g ∈ (S n).group) : f g = (S n).lift ⟨g,hn⟩ := by
    rcases le_total n (idx g) with hle | hle
    · exact (hs _ _ hle).2 g hn (hi g)
    exact ((hs _ _ hle).2 g (hi g) hn).symm
  have hm (g k : G) : f (g*k) = f g * f k := by
    let n := max (idx g) (idx k)
    have hg : g ∈ (S n).group := (hs _ _ (le_max_left _ _)).1 (hi g)
    have hk : k ∈ (S n).group := (hs _ _ (le_max_right _ _)).1 (hi k)
    rw [he _ n ((S n).group.mul_mem hg hk),he _ n hg,he _ n hk]
    exact map_mul (S n).lift ⟨_,hg⟩ ⟨_,hk⟩
  exact ⟨MonoidHom.mk' f hm,fun g => (S (idx g)).solves.proj ⟨_,hi g⟩⟩

end Stage

theorem World.isFreeGroup [Finite Z] [Countable G] (W : World G V I Z)
    (hf : NoFiniteSubgroups G) (hr : ResiduallyP G 2)
    (hv : ∀ v : V, IsFreeGroup (stabilizer G v)) : IsFreeGroup G := by
  let π := FreeGroup.lift (fun g : G => g)
  have hπ : Function.Surjective π := fun g => ⟨FreeGroup.of g, FreeGroup.lift_apply_of⟩
  obtain ⟨C⟩ := actionLift_nonempty hπ hv
  obtain ⟨ρ,hρ⟩ := Stage.split W C hf hr hπ
  have hi : Function.Injective ρ := Function.LeftInverse.injective (g := π) hρ
  let e : G ≃* ρ.range := MulEquiv.ofBijective ρ.rangeRestrict
    ⟨fun x y h => hi (congrArg Subtype.val h),ρ.rangeRestrict_surjective⟩
  exact IsFreeGroup.ofMulEquiv e.symm

end Parafree.Almost
