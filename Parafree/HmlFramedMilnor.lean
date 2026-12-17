module

public import Parafree.HmlFramingInvariant

/-!
# The concordance implication in the standard three-sphere with independent markings
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Orr

namespace RoundConcordance

variable {m : ℕ} {β : Type} [LinearOrder β]
    {D : Diagram (Fin m)} {J : Diagram β}
    (C : RoundConcordance m) (e : β ≃ Fin m) {x : Fin m → TorusCollar m}
    (M : Peripheral D (C.boundary 0) C.tube.low x)
    (N : Peripheral J (C.boundary 1) C.tube.high (x ∘ e))

include M N in
theorem shared_loops :
    ∃ p : ∀ i, Path (x i) (x i),
      Nonempty (Presented D (C.boundary 0) C.tube.low p) ∧
      Nonempty (Presented J (C.boundary 1) C.tube.high (x := x ∘ e) (fun i => p (e i))) := by
  choose p hp using fun i => cls_surj (TorusCollar.parallel (x i) (M.offset i))
  have h₀ := C.end_topology C.low
  have h₁ := C.end_topology C.high
  refine ⟨p,⟨⟨h₀.1,h₀.2.charts,M.o,M.identify,M.route,?_⟩⟩,
    ⟨⟨h₁.1,h₁.2.charts,N.o,N.identify,N.route,?_⟩⟩⟩
  · intro i
    have he := M.parallel i
    rw [← hp] at he
    exact he
  intro i
  have he := C.preferred e M N i
  rw [← hp] at he
  exact he

include C e M N in
theorem invariant [Finite β] : D.presentation.Vanishing ↔ J.presentation.Vanishing := by
  obtain ⟨p,⟨h⟩,⟨k⟩⟩ := C.shared_loops e M N
  exact concordance C.tube e p h k

end RoundConcordance

variable {m : ℕ} (D : Diagram (Fin m))

/-- A framed annulus concordance to a sublink. Both diagrams have their
own peripheral identification. Neither the topology of the exterior nor
agreement of the two framings on preferred curves is assumed. -/
def FramedSublink : Prop :=
  ∃ (n : ℕ) (J : Diagram (Fin n)) (P : Fin n → Prop) (_ : DecidablePred P),
    J.HomologyBoundary ∧ ∃ (C : RoundConcordance m) (e : Subtype P ≃ Fin m)
      (x : Fin m → TorusCollar m), (∀ i, (x i).1 = i) ∧
      Nonempty (Peripheral D (C.boundary 0) C.tube.low x) ∧
      Nonempty (Peripheral (J.sublink P) (C.boundary 1) C.tube.high (x ∘ e))

theorem FramedSublink.marked (h : FramedSublink D) : MarkedSublink D (Round 3) := by
  obtain ⟨n,J,P,hd,hJ,C,e,x,_,⟨M⟩,⟨N⟩⟩ := h
  obtain ⟨p,⟨h₀⟩,⟨h₁⟩⟩ := C.shared_loops e M N
  refine ⟨n,J,P,hd,hJ,⟨?_⟩⟩
  exact {
    U := C.U
    V := C.V
    F := TorusCollar m
    tube := C.tube
    labels := e
    x := x
    loop := p
    bottom := h₀
    top := h₁ }

theorem theoremF_i_framed (h : FramedSublink D) :
    D.presentation.Vanishing ∧ D.decideMilnor = true ∧
      ∀ hv : D.presentation.Vanishing, D.presentation.universalClass hv = 0 := by
  have hv := (FramedSublink.marked D h).vanishes
  exact ⟨hv,D.decideMilnor_spec.mpr hv,D.universal_orr⟩

end Parafree.Pro.Homology.Transport

end

