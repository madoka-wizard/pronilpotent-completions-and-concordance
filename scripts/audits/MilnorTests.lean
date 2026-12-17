import Parafree.HmlDecision

/-! Four finite checks independent of the interpreter. -/
namespace Parafree.Pro.Homology.Orr.Tests
open Parafree.Pro.Homology.Orr
def zeroCross (m : ℕ) : Diagram (Fin m) :=
  ⟨fun _ => 0, fun _ j => Fin.elim0 j, fun _ _ => false⟩
def linked : Diagram (Fin 2) :=
  ⟨fun _ => 1, fun i _ => ⟨1-i,0⟩, fun _ _ => true⟩
def curl : Diagram (Fin 1) :=
  ⟨fun _ => 1, fun i _ => ⟨i,0⟩, fun _ _ => true⟩
example : (zeroCross 0).decideMilnor = true := by decide +kernel
example : (zeroCross 3).decideMilnor = true := by decide +kernel
example : linked.decideMilnor = false := by decide +kernel
example : curl.decideMilnor = true := by decide +kernel

end Parafree.Pro.Homology.Orr.Tests
