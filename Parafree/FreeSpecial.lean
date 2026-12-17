module

public import Parafree.SpecialDescent
public import Parafree.LocalHyperbolic

/-!
# The one-vertex model for a free group
-/

@[expose] public section

noncomputable section

namespace Parafree

universe u

namespace Special

def rose (α : Type u) : Complex α (ULift.{u} Unit) where
  graph := ⟨fun _ _ => False, fun h => h, fun _ h => h⟩
  edge _ _ _ := True
  reverse _ := trivial
  unique _ _ := Subsingleton.elim _ _
  square _ _ h := h.elim

def vertex : ULift.{u} Unit := ⟨()⟩

variable (G : Type u) [Group G] [IsFreeGroup G]

abbrev Letters (G : Type u) [Group G] [IsFreeGroup G] := IsFreeGroup.Generators G

def roseMark : Weight (Letters G) (ULift.{u} Unit) G :=
  fun _ d _ => if d.2 then IsFreeGroup.of d.1 else (IsFreeGroup.of d.1)⁻¹

theorem roseFlat : Flat (rose (Letters G)) (roseMark G) where
  reverse := by
    intro x d y _
    cases hd : d.2 <;> simp [roseMark,flip,hd]
  square _ _ h := h.elim

theorem roseGenerates (x : G) :
    ∃ n, Walk (rose (Letters G)) (roseMark G) (roseMark G) vertex vertex x x n := by
  let e := IsFreeGroup.mulEquiv G
  have oneEdge (d : Dir (Letters G)) :
      Walk (rose (Letters G)) (roseMark G) (roseMark G) vertex vertex
        (roseMark G vertex d vertex) (roseMark G vertex d vertex) 1 := by
    have hh := Walk.cons (C := rose (Letters G)) (d := d) (x := vertex)
      (a := roseMark G) (b := roseMark G) (show (rose (Letters G)).edge vertex d vertex from trivial)
      (.nil vertex)
    simpa only [mul_one] using hh
  obtain ⟨w,rfl⟩ := e.surjective x
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact ⟨0,.nil _⟩
  | of i => exact ⟨1,oneEdge (i,true)⟩
  | inv_of i _ => rw [map_inv]; exact ⟨1,oneEdge (i,false)⟩
  | mul x y hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    rw [map_mul]
    exact ⟨_,hm.append hn⟩

theorem roseUniversal (D : Type u) [Group D] (b : Weight (Letters G) (ULift.{u} Unit) D)
    (hb : Flat (rose (Letters G)) b) :
    ∃ f : G →* D, ∀ {g h n}, Walk (rose (Letters G)) (roseMark G) b
      vertex vertex g h n → f g = h := by
  let val (i : Letters G) := b vertex (i,true) vertex
  let f : G →* D := IsFreeGroup.lift val
  have he (x : ULift.{u} Unit) (d : Dir (Letters G)) (y : ULift.{u} Unit) :
      f (roseMark G x d y) = b x d y := by
    rw [Subsingleton.elim x vertex, Subsingleton.elim y vertex]
    rcases d with ⟨i,_|_⟩
    · change IsFreeGroup.lift val ((IsFreeGroup.of i)⁻¹) = _
      rw [map_inv, IsFreeGroup.lift_of]
      exact inv_eq_of_mul_eq_one_right (hb.reverse (x := vertex) (y := vertex) (d := (i,true))
        trivial)
    · exact IsFreeGroup.lift_of val i
  have hp {x y g h n} (p : Walk (rose (Letters G)) (roseMark G) b x y g h n) : f g = h := by
    induction p with
    | nil x => exact map_one _
    | cons h _ ih => rw [map_mul, he, ih]
  exact ⟨f,fun p => hp p⟩

def roseModel : Model G (Letters G) (ULift.{u} Unit) where
  space := rose _
  root := vertex
  mark := roseMark G
  flat := roseFlat G
  connected y := by
    rw [Subsingleton.elim y vertex]
    exact ⟨1,0,.nil _⟩
  generates := roseGenerates G
  universal := roseUniversal G

end Special

theorem compactSpecial_free (G : Type u) [Group G] [Group.FG G] [IsFreeGroup G] :
    CompactSpecial G :=
  ⟨IsFreeGroup.Generators G, ULift.{u} Unit, finite_free_generators G, inferInstance,
    ⟨Special.roseModel G⟩⟩

theorem consequenceE_free (G : Type u) [Group G] [Group.FG G] [IsFreeGroup G] :
    VirtuallyCompactSpecial G ∧ IntegrallyLinear G :=
  ⟨(compactSpecial_free G).virtually,(compactSpecial_free G).integrallyLinear⟩

end Parafree
