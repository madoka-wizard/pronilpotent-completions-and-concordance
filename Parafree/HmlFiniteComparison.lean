module

public import Parafree.HmlFixed
import Lean.Elab.Tactic.Omega

/-!
# The regular representation generates the homology functor on finite modules
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cover

open CategoryTheory CategoryTheory.Limits Family

variable {Q : Type} [Group Q] {p e : ℕ} [Fact p.Prime] (hp : IsPGroup p Q)
    {F : Rep.{0} (ZMod (p^e)) Q ⥤ ModuleCat.{0} (ZMod (p^e))} [F.Additive] (hF : ExactOn F)
    {z : Bits → F.obj (regular (ZMod (p^e)) Q)}
    (hb : Function.Bijective (compare F z (M := Surface.trivial (ZMod (p^e)) Q)))

include hp hF hb in
theorem finite_onto (M : Rep.{0} (ZMod (p^e)) Q) [Finite M] : Onto F z M := by
  induction h : Nat.card M using Nat.strong_induction_on generalizing M with
  | h n ih =>
    rcases subsingleton_or_nontrivial M with hs|hn
    · have h₀ : 𝟙 M = 0 := (Rep.isZero_iff _ _ M |>.mpr hs).eq_of_src _ _
      have h₁ : 𝟙 (F.obj M) = 0 := by rw [← F.map_id,h₀,F.map_zero]
      have h₂ : Subsingleton (F.obj M) :=
        ModuleCat.subsingleton_of_isZero ((IsZero.iff_id_eq_zero _).mpr h₁)
      exact fun _ => ⟨0,Subsingleton.elim _ _⟩
    obtain ⟨U,N,i,g,t,hz,hs,ht,hfin,hlt⟩ := step hp M
    have hu : Onto F z U :=
      onto_image F z t (map_surj hF t ((Rep.epi_iff_surjective _).mp ht)) hb.2
    exact onto_middle hF z hs hu (ih _ (hlt.trans_eq h) N rfl)

include hp hF hb in
theorem finite_injective (M : Rep.{0} (ZMod (p^e)) Q) [Finite M] : InjectiveAt F z M := by
  induction h : Nat.card M using Nat.strong_induction_on generalizing M with
  | h n ih =>
    rcases subsingleton_or_nontrivial M with hs|hn
    · exact fun _ _ _ => Subsingleton.elim _ _
    obtain ⟨U,N,i,g,t,hz,hs,ht,hfin,hlt⟩ := step hp M
    have hs' : (ShortComplex.mk _ _ (kernel.condition t)).ShortExact :=
      {exact := ShortComplex.exact_kernel t}
    have hf : Finite ↥(kernel t : Rep.{0} (ZMod (p^e)) Q) := Finite.of_injective _ ((Rep.mono_iff_injective
      (kernel.ι t)).mp inferInstance)
    have hu : InjectiveAt F z U :=
      injective_right hF z hs' (finite_onto hp hF hb (kernel t)) hb.1
    exact injective_middle hF z hs hu (ih _ (hlt.trans_eq h) N rfl)

variable {α : Type} [Finite α] [Nontrivial α] [Finite Q] (π : P α →* Q)

include hp in
/-- A family of homology classes inducing a natural isomorphism on finite
coefficient modules. The basis downstairs is its image under augmentation. -/
theorem finite_comparison (e : ℕ) (he : 1 ≤ e) :
    let R := ZMod (p^e)
    let T := functor π R 2
    let _ := homology_additive R (P α) 2
    ∃ z : Bits → T.obj (regular R Q), ∀ M : Rep.{0} R Q, Finite M →
      Function.Bijective (compare T z (M := M)) := by
  let R := ZMod (p^e)
  let T := functor π R 2
  let _ := homology_additive R (P α) 2
  have ht : ExactOn T := fun {_} hs => exact_second π hp hs
  have hm : 2 ≤ p^e := (Fact.out : p.Prime).two_le.trans
    (Nat.le_self_pow (by omega) p)
  obtain ⟨b⟩ := modular_basis α (p^e) hm
  have hs : Function.Surjective (T.map (aug R Q)) := map_surj ht _ aug_surj
  choose v hv using fun s => hs (b s)
  have hc := base_comparison T v b hv
  exact ⟨v,fun M _ => ⟨finite_injective hp ht hc M,finite_onto hp ht hc M⟩⟩

end Parafree.Pro.Homology.Cover
