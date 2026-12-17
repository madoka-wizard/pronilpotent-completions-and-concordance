module

public import Parafree.ProShared
public import Parafree.KernelAction
public import Parafree.CoherentKernel
public import Parafree.FiniteExtensionFP
import Lean.Elab.Tactic.Omega

/-!
# Free kernels in p-power index subgroups and local finite presentation
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u

open Fractions

variable {α G : Type u} [Group G] {p : ℕ} {e : G →* P α} {M : Model G p}
  {T : Tower G} {S : System T M} {m : ℕ} {A : Family M.act} {L : Window S m}

theorem kernel_free [Group.FG G] (he : Function.Injective e) (R : Prepared L A) :
    IsFreeGroup L.W.char.ker := by
  have : Countable G := countable_fg G
  have : NeZero p := ⟨S.prime.ne_zero⟩
  have hi := kernelInclusion_injective L.W.char
  have hf := noFiniteSubgroups_of_residually_all_primes (residual_sub he)
  exact R.cocycle.free (hf.of_injective _ hi)
    (Almost.on_subgroup (residual_sub he 2 Nat.prime_two) hi) (R.cyclic (cyclic_sub he))

theorem local_cover [Group.FG G] [Nontrivial G] (he : Function.Injective e)
    (hp : p.Prime) : HasFreeKernelCover G p := by
  obtain ⟨M,hM⟩ := finite_model he hp
  obtain ⟨T,hs,ht⟩ := hM.system
  obtain ⟨A⟩ := hM.family
  obtain ⟨m,L,⟨R⟩⟩ := prepare hs A
  exact ⟨T.H m,T.open_normal _,(ht m).pindex hp,L.W.char,
    L.W.surjective L.onto,kernel_free he R⟩

theorem local_coherence [Group.FG G] (he : Function.Injective e) : Coherent G := by
  rcases subsingleton_or_nontrivial G with hs|ht
  · let _ : Unique G := ⟨⟨1⟩,fun _ => hs.elim _ _⟩
    let _ : IsFreeGroup G :=
      IsFreeGroup.ofMulEquiv (MulEquiv.ofUnique : FreeGroup (Fin 0) ≃* G)
    exact coherent_free G
  obtain ⟨H,_,⟨a,ha⟩,χ,_,hf⟩ := local_cover he Nat.prime_two
  let _ : H.FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (ha ▸ pow_ne_zero a Nat.prime_two.ne_zero)
  exact Coherence.of_finite_index (H := H) (Coherence.coherent χ
    (Almost.on_subgroup (residual_sub he 2 Nat.prime_two) H.subtype_injective))

theorem finitely_presented (H : Subgroup (P α)) (hf : H.FG) :
    Group.IsFinitelyPresented H := by
  let _ := (Group.fg_iff_subgroup_fg _).mpr hf
  have h := local_coherence H.subtype_injective
  let _ := h ⊤ (Group.fg_def.mp inferInstance)
  exact Group.IsFinitelyPresented.equiv Subgroup.topEquiv

end Parafree.Pro
