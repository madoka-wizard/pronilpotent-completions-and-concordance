module

public import Parafree.HmlIntervalCircle

/-!
# Generating all paths on a disk wall by the ordinary interval traversal
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Transport

open Set Filter Topology unitInterval

open Handle Metric

namespace Slicing

namespace Relations


abbrev Wall := Unit × LoopSphere

def clock : Wall ≃ₜ MeridianCircle :=
  (Homeomorph.uniqueProd Unit _).trans unitCircle

def base : Wall := clock.symm 0

def circuit : Path base base := turn.map clock.symm.continuous

theorem wall_basis : LocalBasis Wall := circle_basis.homeo clock

theorem powers (z : FundamentalGroup Wall base) : ∃ n : ℤ, cls circuit ^ n = z := by
  let e := MulEquiv.ofBijective _ (homeo_pi clock.symm (0:MeridianCircle))
  have ht : generator period = cls turn := by
    unfold generator
    exact (period.symm_apply_eq).mpr one_turn.symm
  obtain ⟨w,rfl⟩ := e.surjective z
  obtain ⟨n,hn⟩ := generator_powers period w
  rw [ht] at hn
  exact ⟨n,(map_zpow e (cls turn) n).symm.trans (congrArg e hn)⟩

variable {A : Type} [TopologicalSpace A] {o : A}

def follow (p : Path o o) : C(Wall,A) := (traverse p).comp (cmap clock)

theorem along (p : Path o o) (t : I) : follow p (circuit t) = p t := by
  change traverse p (clock (clock.symm (turn t))) = _
  rw [Homeomorph.apply_symm_apply,traverse_turn]

theorem origin (p : Path o o) : follow p base = o := by
  have h := along p 0
  rwa [circuit.source,p.source] at h

theorem trivial_gauge {G : Type} [Group G] {f : Wall → Wall → G}
    (hf : Flat univ f) (he : Travels f circuit 1) :
    ∃ a, Gauge univ 1 f a := by
  have := path_circle
  have := clock.symm.surjective.pathConnectedSpace clock.symm.continuous
  obtain ⟨φ,hφ⟩ := hf.holonomy base
  have ht : φ (cls circuit) = 1 := inv_eq_one.mp ((hφ circuit).unique he)
  have hs (p : Path base base) : (Flat.one (G := G) univ).weight p = hf.weight p := by
    obtain ⟨n,hn⟩ := powers (cls p)
    have hp : φ (cls p) = 1 := by rw [← hn,map_zpow,ht,one_zpow]
    have h := hφ p
    rw [hp,inv_one] at h
    rw [← h.unique (hf.follows _)]
    apply (Flat.follows _ _).unique
    exact ⟨1,fun _ => ⟨univ,univ_mem,fun _ _ _ _ => one_mul _⟩,by simp⟩
  obtain ⟨a,_,ha⟩ := (Flat.one _).gauge_of_loops hf wall_basis.charts base hs
  exact ⟨a,ha⟩

end Relations

end Slicing

end Parafree.Pro.Homology.Transport

end

