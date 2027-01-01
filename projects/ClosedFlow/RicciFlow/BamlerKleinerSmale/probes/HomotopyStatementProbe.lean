import Mathlib.Topology.Homotopy.Equiv

namespace GenSmaleStatementProbe

universe u v

def IsHomotopyEquivalence {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (i : C(X, Y)) : Prop :=
  ∃ r : C(Y, X),
    (r.comp i).Homotopic (ContinuousMap.id X) ∧
    (i.comp r).Homotopic (ContinuousMap.id Y)

example {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (i : C(X, Y)) :
    IsHomotopyEquivalence i ↔
      ∃ e : ContinuousMap.HomotopyEquiv X Y, (e : X → Y) = (i : X → Y) := by
  constructor
  · rintro ⟨r, hleft, hright⟩
    exact ⟨⟨i, r, hleft, hright⟩, rfl⟩
  · rintro ⟨e, he⟩
    have hei : e.toFun = i := ContinuousMap.ext (congrFun he)
    refine ⟨e.invFun, ?_, ?_⟩
    · simpa only [← hei] using e.left_inv
    · simpa only [← hei] using e.right_inv

end GenSmaleStatementProbe
