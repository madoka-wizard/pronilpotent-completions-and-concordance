module

public import Parafree.Truncation
public import Parafree.Chain

/-!
# From a separating derivation to the free kernel

The proof in this file uses three external inputs as explicit hypotheses:
separation, realization by two integral expansions, and affine almost
stability. No property of vertex stabilizers is among these hypotheses.
-/

@[expose] public section

namespace Parafree

open MulAction

universe u v w z a b c

variable {G : Type u} [Group G] {K : Type v} [Group K] {p : ℕ}

def CyclicCentralizers (G : Type u) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → IsCyclic (Subgroup.centralizer ({g} : Set G))

theorem CyclicCentralizers.of_injective (h : CyclicCentralizers G)
    (f : K →* G) (hf : Function.Injective f) : CyclicCentralizers K := by
  intro g hg
  have hfg : f g ≠ 1 := fun he => hg (hf (he.trans f.map_one.symm))
  let C := Subgroup.centralizer ({f g} : Set G)
  let H := Subgroup.centralizer ({g} : Set K)
  let _ : IsCyclic C := h _ hfg
  have hmem (x : H) : f x ∈ C := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.mp x.property]
  let φ : H →* C := (f.comp H.subtype).codRestrict C hmem
  exact isCyclic_of_injective φ (fun x y he => Subtype.ext (hf (congrArg Subtype.val he)))

/-- The cocycle law and implication (2) on p. 2 of the draft. -/
structure SeparatingDerivation (G : Type u) [Group G]
    (A : Type a) [DivisionRing A] (Y : Type b) [AddCommGroup Y] [Module A Y] where
  act : G →* A
  val : G → Y
  product : ∀ g h, val (g * h) = val g + act g • val h
  separates : ∀ g h, g ≠ 1 → ∀ t : A, val h = t • val g → Commute g h

variable {A : Type a} [DivisionRing A] {Y : Type b} [AddCommGroup Y] [Module A Y]
  {D : Type w} [DivisionRing D] {X : Type z} [AddCommGroup X] [Module D X]
  {ι : Type c} {W : LaurentWindow D X ι}

namespace IntegralExpansion

variable (d : IntegralExpansion K p W)

/-- Transporting a scalar dependence in kernel coordinates back to the
ambient module. The coordinate map only needs to respect left scalars. -/
structure Represents (δ : SeparatingDerivation G A Y) (f : K →* G) where
  fieldMap : D →+* A
  realize : X → Y
  scalar : ∀ a x, realize (a • x) = fieldMap a • realize x
  commutes : ∀ g, realize (d.b g) = δ.val (f g)

theorem a_sub_one_ne (hp : p.Prime) (g : K) (hg : g ≠ 1) :
    d.embed (regular K p g) - 1 ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hz
  have hh : regular K p g = regular K p 1 := d.faithful
    ((sub_eq_zero.mp hz).trans (by rw [map_one, map_one]))
  exact hg (MonoidAlgebra.of_injective hh)

theorem separates_normalized (hp : p.Prime)
    {δ : SeparatingDerivation G A Y} {f : K →* G}
    (hf : Function.Injective f) (hr : d.Represents δ f) (g h : K)
    (hg : g ≠ 1) (hh : h ≠ 1)
    (he : (d.embed (regular K p g) - 1)⁻¹ • d.b g =
      (d.embed (regular K p h) - 1)⁻¹ • d.b h) : Commute g h := by
  let t := (d.embed (regular K p h) - 1) * (d.embed (regular K p g) - 1)⁻¹
  have hdep : d.b h = t • d.b g := by
    dsimp only [t]
    rw [mul_smul, he, smul_inv_smul₀ (d.a_sub_one_ne hp h hh)]
  have hδ : δ.val (f h) = hr.fieldMap t • δ.val (f g) := by
    rw [← hr.commutes, ← hr.commutes, hdep, hr.scalar]
  have hc := δ.separates _ _ (fun hfg => hg (hf (hfg.trans f.map_one.symm))) _ hδ
  exact hf (by rw [map_mul, map_mul, hc.eq])

variable [Finite ι]

theorem stabilizer_cyclic (hp : p.Prime) (hc : CyclicCentralizers K)
    {δ : SeparatingDerivation G A Y} {f : K →* G}
    (hf : Function.Injective f) (hr : d.Represents δ f)
    (v : d.cocycle.Vertex) : IsCyclic (stabilizer K v) :=
  W.isCyclic_of_affine_fixed (stabilizer K v) (fun g => d.embed (regular K p g)) d.b
    (fun i n => d.embed (v.coord (.inl (i,n))))
    (fun i n => d.embed (v.coord (.inr (i,n))))
    (d.a_sub_one_ne hp) (fun g _ => d.common g)
    (fun _ hg => d.vertex_plus hg) (fun _ hg => d.vertex_minus hg)
    (d.separates_normalized hp hf hr) hc

theorem isFreeGroup (hp : p.Prime) (ht : d.cocycle.HasTree)
    {δ : SeparatingDerivation G A Y} {f : K →* G}
    (hf : Function.Injective f) (hr : d.Represents δ f)
    (hcy : CyclicCentralizers G) (hfin : NoFiniteSubgroups G) :
    IsFreeGroup K :=
  ht.isFreeGroup (hfin.of_injective f hf)
    (d.stabilizer_cyclic hp (hcy.of_injective f hf) hf hr)

end IntegralExpansion

/-- Inclusion of the kernel of a character on a subgroup. -/
def kernelInclusion {H : Subgroup G} (χ : H →* Multiplicative ℤ) : χ.ker →* G :=
  H.subtype.comp χ.ker.subtype

theorem kernelInclusion_injective {H : Subgroup G} (χ : H →* Multiplicative ℤ) :
    Function.Injective (kernelInclusion χ) :=
  H.subtype_injective.comp χ.ker.subtype_injective

-- Independent sizes are needed for the coordinates and the division rings.
set_option linter.checkUnivs false in
/-- The output required of the two-expansion argument at a specific level.
The index of the level, the character, and the expansions constitute the
witness. Freeness and the existence of a tree are separate conclusions. -/
structure LevelExpansion (δ : SeparatingDerivation G A Y) (p : ℕ) where
  i : ℕ
  χ : pSeries G p i →* Multiplicative ℤ
  onto : Function.Surjective χ
  D : Type w
  [division : DivisionRing D]
  X : Type z
  [additive : AddCommGroup X]
  [moduleD : Module D X]
  ι : Type c
  [finite : Finite ι]
  window : LaurentWindow D X ι
  data : IntegralExpansion χ.ker p window
  compatible : data.Represents δ (kernelInclusion χ)

attribute [instance] LevelExpansion.division LevelExpansion.additive
  LevelExpansion.moduleD LevelExpansion.finite

theorem IsParafree.hasFreeKernelCover_of_level [Group.FG G] [Nontrivial G] {r : ℕ}
    (h : IsParafree G r) (hp : p.Prime) (hcy : CyclicCentralizers G)
    (hfin : NoFiniteSubgroups G) {δ : SeparatingDerivation G A Y}
    (L : LevelExpansion δ p) (ht : L.data.cocycle.HasTree) : HasFreeKernelCover G p := by
  exact ⟨pSeries G p L.i, inferInstance, h.series_index hp L.i, L.χ, L.onto,
    L.data.isFreeGroup hp ht (kernelInclusion_injective _) L.compatible hcy hfin⟩

end Parafree
