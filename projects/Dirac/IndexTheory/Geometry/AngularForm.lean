import IndexTheory.Geometry.AngularNumeratorZero
import IndexTheory.Geometry.AngularNumeratorOne
import IndexTheory.Geometry.AngularCombination4

/-! # Chern's angular form constructed from the actual metric connection

The coefficients use the positive-sign convention for ∇eⱼ = Σᵢ eᵢωⁱⱼ.
The numerators use the intrinsic metric volume, tautological section,
and actual Levi–Civita connection and curvature. Derivative and fiber
normalization identities are proved separately, not assumed here.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.AngularForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

/-- The actual four-dimensional Chern angular form on the metric unit sphere bundle. -/
def four (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    DifferentialForm SModel (MetricUnitTangent g) 3 :=
  combineAngularNumerators4 (zeroNumerator g o) (oneNumerator g o)

/-- Reversing the ambient orientation reverses the angular form. -/
theorem four_opposite (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    four g o.opposite = -four g o := by
  simp only [four, combineAngularNumerators4, zeroNumerator_opposite,
    oneNumerator_opposite, smul_neg, neg_add_rev, add_comm]

end IndexTheory.AngularForm
