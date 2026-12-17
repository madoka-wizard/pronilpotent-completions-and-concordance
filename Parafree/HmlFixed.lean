module

public import Parafree.HmlDiagram
import Lean.Elab.Tactic.Omega

/-!
# Removing a nonzero cyclic trivial submodule of a finite p-primary module
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Cover

open CategoryTheory CategoryTheory.Limits

variable {Q : Type} [Group Q] {p e : ℕ} [Fact p.Prime] (hp : IsPGroup p Q)

include hp in
theorem nonzero_fixed (M : Rep.{0} (ZMod (p^e)) Q) [Finite M] [Nontrivial M] :
    ∃ x : M, x ≠ 0 ∧ ∀ g, M.ρ g x = x := by
  let _ : MulAction Q M :=
    { smul := fun g x => M.ρ g x
      one_smul := fun x => by change M.ρ 1 x = x; rw [map_one,Module.End.one_apply]
      mul_smul := fun g h x => by
        change M.ρ (g*h) x = M.ρ g (M.ρ h x)
        rw [map_mul,Module.End.mul_apply] }
  have hm : IsPGroup p (Multiplicative M) := by
    intro m
    refine ⟨e,?_⟩
    change p ^ e • m.toAdd = (0 : M)
    rw [← Nat.cast_smul_eq_nsmul (ZMod (p^e)),ZMod.natCast_self,zero_smul]
  have hd : p ∣ Nat.card M := hm.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  have hz : (0 : M) ∈ MulAction.fixedPoints Q M := fun q => map_zero (M.ρ q)
  obtain ⟨x,hx,hne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hd hz
  exact ⟨x,Ne.symm hne,fun q => hx q⟩

variable {R : Type} [CommRing R]

theorem fixed_span {M : Rep.{0} R Q} {x : M} (h : ∀ g, M.ρ g x = x)
    (q : Q) : (Submodule.span R {x}) ≤ (Submodule.span R {x}).comap (M.ρ q) := by
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  change M.ρ q x ∈ Submodule.span R {x}
  rw [h]
  exact Submodule.subset_span (Set.mem_singleton _)

theorem cyclic_subrep (M : Rep.{0} R Q) (x : M) (hx : x ≠ 0) (h : ∀ g, M.ρ g x = x) :
    ∃ (U : Rep.{0} R Q) (i : U ⟶ M) (t : Surface.trivial R Q ⟶ U),
      Mono i ∧ Epi t ∧ Nontrivial U := by
  let W := Submodule.span R {x}
  let U := M.subrepresentation W (fixed_span h)
  let i := M.subtype W (fixed_span h)
  let y : U := ⟨x,Submodule.subset_span (Set.mem_singleton _)⟩
  let t : Surface.trivial R Q ⟶ U := Rep.ofHom
    ⟨LinearMap.toSpanSingleton R U y,by
      intro q
      apply LinearMap.ext
      intro r
      change r • y = U.ρ q (r • y)
      have hh : U.ρ q y = y := Subtype.ext (h q)
      rw [map_smul,hh]⟩
  refine ⟨U,i,t,(Rep.mono_iff_injective _).mpr W.injective_subtype,
    (Rep.epi_iff_surjective _).mpr ?_,⟨⟨y,0,fun he => hx (congrArg Subtype.val he)⟩⟩⟩
  intro u
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp u.property
  exact ⟨r,Subtype.ext hr⟩

theorem smaller {M N : Rep.{0} R Q} [Finite M] (f : M ⟶ N) [Epi f]
    {x : M} (hx : x ≠ 0) (h : f.hom x = 0) : Nat.card N < Nat.card M := by
  have hs := (Rep.epi_iff_surjective f).mp inferInstance
  by_contra! hle
  exact hx ((hs.bijective_of_nat_card_le hle).1 (h.trans (map_zero _).symm))

include hp in
theorem step (M : Rep.{0} (ZMod (p^e)) Q) [Finite M] [Nontrivial M] :
    ∃ (U N : Rep.{0} (ZMod (p^e)) Q) (i : U ⟶ M) (g : M ⟶ N)
        (t : Surface.trivial (ZMod (p^e)) Q ⟶ U) (hz : i ≫ g = 0),
      (ShortComplex.mk i g hz).ShortExact ∧ Epi t ∧ Finite N ∧ Nat.card N < Nat.card M := by
  obtain ⟨x,hx,h⟩ := nonzero_fixed hp M
  obtain ⟨U,i,t,hi,ht,hu⟩ := cyclic_subrep M x hx h
  let g := cokernel.π i
  have hs : (ShortComplex.mk _ _ (cokernel.condition i)).ShortExact :=
    {exact := ShortComplex.exact_cokernel i}
  refine ⟨U,cokernel i,i,g,t,cokernel.condition i,hs,ht,
    Finite.of_surjective _ ((Rep.epi_iff_surjective g).mp inferInstance),?_⟩
  obtain ⟨y,hy⟩ := exists_ne (0 : U)
  have he : i.hom y ≠ 0 := fun h' => hy ((Rep.mono_iff_injective i).mp hi
    (h'.trans (map_zero _).symm))
  exact smaller g he (congrArg (fun u : U ⟶ cokernel i => u.hom y) (cokernel.condition i))

end Parafree.Pro.Homology.Cover
