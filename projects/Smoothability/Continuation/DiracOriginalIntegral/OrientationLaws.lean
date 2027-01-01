import Continuation.DeterminantOrientation.Donor.ManifoldOrientation

/-! Original orientation extensionality, chart coordinates and opposite orientation. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ManifoldOrientation

variable {I M} {n : ℕ} [FiniteDimensional ℝ E]

@[ext]
theorem ext {o₁ o₂ : ManifoldOrientation I M n}
    (h : ∀ x, o₁.orientation x = o₂.orientation x) : o₁ = o₂ := by
  cases o₁
  cases o₂
  congr
  exact funext h

def inChart (o : ManifoldOrientation I M n) (p x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    Orientation ℝ E (Fin n) :=
  Orientation.map (Fin n) (tangentChartEquiv I M p x hx) (o.orientation x)

def opposite (o : ManifoldOrientation I M n) : ManifoldOrientation I M n where
  dimension_eq := o.dimension_eq
  orientation x := -o.orientation x
  locally_constant p x hx := by
    obtain ⟨U, hUopen, hxU, hU, h⟩ := o.locally_constant p x hx
    refine ⟨U, hUopen, hxU, hU, fun y hy ↦ ?_⟩
    simpa only [Orientation.map_neg] using congrArg Neg.neg (h y hy)

@[simp]
theorem opposite_orientation (o : ManifoldOrientation I M n) (x : M) :
    o.opposite.orientation x = -o.orientation x := rfl

@[simp]
theorem opposite_opposite (o : ManifoldOrientation I M n) :
    o.opposite.opposite = o := by
  apply ManifoldOrientation.ext
  intro x
  exact neg_neg (o.orientation x)

end ManifoldOrientation
end DifferentialGeometry
