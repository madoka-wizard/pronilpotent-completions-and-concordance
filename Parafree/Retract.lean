module

public import Parafree.RelativeSplitting
public import Parafree.PSeries
import Lean.Elab.Tactic.Omega

/-!
# Rank drops at proper retracts of residually p groups
-/

@[expose] public section

namespace Parafree

universe u v w

open MulAction
open scoped commutatorElement

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {V : Type w} [MulAction G V]
  {p : ℕ} {H : Subgroup G}

theorem RootedTree.retract (T : RootedTree V) [MulAction G T.Edge]
    (hc : T.Compatible G) (he : ∀ e : T.Edge, stabilizer G e = ⊥) (w : V) :
    ∃ r : G →* stabilizer G w, ∀ x : stabilizer G w, r x.val = x := by
  classical
  let U := stabilizer G w
  let π := MonoidHom.fst G U
  have hp : Function.Surjective π := fun g => ⟨(g,1),rfl⟩
  let f (v : V) (g : G) : G × U := (g, if h : v = w ∧ g ∈ U then ⟨g,h.2⟩ else 1)
  have hm (v : V) (g k : G) (hg : g • v = v) (hk : k • v = v) :
      f v (g*k) = f v g * f v k := by
    rcases eq_or_ne v w with rfl | hn
    · have h₁ : g ∈ U := mem_stabilizer_iff.mpr hg
      have h₂ : k ∈ U := mem_stabilizer_iff.mpr hk
      simp only [f,h₁,h₂,U.mul_mem h₁ h₂,and_self,dif_pos]
      rfl
    simp [f,hn]
  obtain ⟨ρ,_,_,_,_,_,hρ⟩ := T.relative_split hc hp he w f (fun _ _ _ => rfl) hm
  refine ⟨(MonoidHom.snd G U).comp ρ,fun x => ?_⟩
  change (ρ x.val).2 = x
  rw [hρ _ (mem_stabilizer_iff.mp x.property)]
  simp [f,U,x.property]

/-- Restriction to H distinguishes all maps to a finite p-group if
it distinguishes the characters of order p. -/
theorem eq_hom_of_characters [Finite Q] (hp : p.Prime) (hq : IsPGroup p Q)
    (hi : Function.Injective (fun f : G →* Cp p => f.comp H.subtype))
    (a b : G →* Q) (he : ∀ x ∈ H, a x = b x) : a = b := by
  let _ : Fact p.Prime := ⟨hp⟩
  have step (i : ℕ) (x : G) : a x * (b x)⁻¹ ∈ lowerCentral Q i := by
    induction i generalizing x with
    | zero => exact Subgroup.mem_top _
    | succ i ih =>
      let N := lowerCentral Q (i+1)
      let q := QuotientGroup.mk' N
      let d (g : G) := q (a g * (b g)⁻¹)
      have hd (g k : G) : d (g*k) = d g * d k := by
        have hc : ⁅a k * (b k)⁻¹, b g⁆ ∈ N :=
          Subgroup.commutator_mem_commutator (ih k) (Subgroup.mem_top _)
        have eq : q (a k * (b k)⁻¹) * q (b g) = q (b g) * q (a k * (b k)⁻¹) := by
          rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
          exact (QuotientGroup.eq_one_iff _).mpr hc
        change q (a (g*k) * (b (g*k))⁻¹) =
          q (a g * (b g)⁻¹) * q (a k * (b k)⁻¹)
        rw [map_mul a,map_mul b,mul_inv_rev, ← mul_assoc, mul_assoc (a g),
          map_mul q (a g * _), map_mul q (a g), map_mul q (a g) ((b g)⁻¹),
          map_inv q,mul_assoc,mul_assoc]
        exact congrArg (q (a g) * ·) (Commute.inv_right eq).eq
      let f : G →* Q ⧸ N := MonoidHom.mk' d hd
      apply (QuotientGroup.eq_one_iff (N := N) _).mp
      change d x = 1
      by_contra hn
      let _ : Nontrivial f.range := ⟨⟨f.rangeRestrict x,1,
        fun heq => hn (congrArg Subtype.val heq)⟩⟩
      obtain ⟨φ,hφ⟩ := finite_p_group_character hp ((hq.to_quotient N).to_subgroup f.range)
      have ht : φ.comp f.rangeRestrict = 1 := by
        apply hi
        apply MonoidHom.ext
        intro y
        have h1 : f.rangeRestrict y.val = 1 := by
          apply Subtype.ext
          change q (a y.val * (b y.val)⁻¹) = 1
          rw [he _ y.property,mul_inv_cancel,map_one]
        change φ (f.rangeRestrict y.val) = 1
        rw [h1,map_one]
      obtain ⟨t,ht'⟩ := exists_ne (1 : Cp p)
      obtain ⟨z,rfl⟩ := (hφ.comp f.rangeRestrict_surjective) t
      exact ht' (DFunLike.congr_fun ht z)
  obtain ⟨i,hi'⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hq.isNilpotent
  apply MonoidHom.ext
  intro x
  have h := step i x
  change lowerCentral Q i = ⊥ at hi'
  rwa [hi',Subgroup.mem_bot,mul_inv_eq_one] at h

theorem ResiduallyP.retract_top (h : ResiduallyP G p) (hp : p.Prime)
    (r : G →* H) (hr : ∀ x : H, r x.val = x)
    (hi : Function.Injective (fun f : G →* Cp p => f.comp H.subtype)) : H = ⊤ := by
  apply top_unique
  intro x _
  by_contra hx
  have hn : x * (r x).val⁻¹ ≠ 1 :=
    fun e => hx ((mul_inv_eq_one.mp e).symm ▸ (r x).property)
  obtain ⟨D,_,_,hd,a,ha⟩ := h _ hn
  have he : a = a.comp (H.subtype.comp r) := by
    apply eq_hom_of_characters hp hd hi
    intro g hg
    change a g = a (r g).val
    rw [hr (⟨g,hg⟩ : H)]
  apply ha
  rw [map_mul,map_inv,mul_inv_eq_one]
  exact DFunLike.congr_fun he x

end Parafree
