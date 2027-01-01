import IndexTheory.Geometry.ProductCollarA4Split
import IndexTheory.Analysis.InteriorParametrixStar
import IndexTheory.Analysis.OneFormHeatKernel
import IndexTheory.Analysis.TwoFormHeatKernel
import DifferentialGeometry.Analysis.Heat.Kernel.Basic

/-! # The actual closed Hodge heat kernels in all five degrees

Degrees zero, one and two use the constructed scalar and alternating heat
semigroups. Degrees three and four are their conjugates under the metric Hodge
star, with the inverse star at the source. Every degree is extended by zero at
nonpositive times, so the same family can be used in the global kernel interfaces.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff
namespace IndexTheory.A4Geom
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

/-- The canonical closed de Rham heat kernels, using the constructed low-degree
heat semigroups and the actual inverse Hodge stars in complementary degrees. -/
def closedHodgeHeatKernels (W : Whitney.Data E4 M)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4) :
    InteriorKernels M where
  G₀ t x y := if 0 < t then heatKernel g t x y • ContinuousLinearMap.id ℝ
    (E4 [⋀^Fin 0]→L[ℝ] ℝ) else 0
  G₁ t x y := if ht : 0 < t then oneFormHeatKernel g o t ht x y else 0
  G₂ t x y := if ht : 0 < t then Analysis.twoFormHeatKernel g o t ht x y else 0
  G₃ t x y := if ht : 0 < t then
    (W.opFibre (metricHodgeStarOneForm g o).toLinearMap x).comp
      ((oneFormHeatKernel g o t ht x y).comp
        (W.opFibre (metricHodgeStarOneForm g o).symm.toLinearMap y)) else 0
  G₄ t x y := if 0 < t then
    (W.opFibre (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x).comp
      ((heatKernel g t x y • ContinuousLinearMap.id ℝ (E4 [⋀^Fin 0]→L[ℝ] ℝ)).comp
        (W.opFibre (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y)) else 0

variable (W : Whitney.Data E4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)

/-- The scalar component is the actual positive-time heat kernel on zero-forms. -/
@[simp] theorem closedHodgeHeatKernels_zero {t : ℝ} (ht : 0 < t) (x y : M) :
    (closedHodgeHeatKernels W g o).G₀ t x y =
      heatKernel g t x y • ContinuousLinearMap.id ℝ (E4 [⋀^Fin 0]→L[ℝ] ℝ) := by
  simp [closedHodgeHeatKernels, ht]

/-- The one-form component is the actual alternating one-form heat kernel. -/
@[simp] theorem closedHodgeHeatKernels_one {t : ℝ} (ht : 0 < t) (x y : M) :
    (closedHodgeHeatKernels W g o).G₁ t x y = oneFormHeatKernel g o t ht x y := by
  simp [closedHodgeHeatKernels, ht]
  rfl

/-- The middle-degree component is exactly the heat kernel entering the local signature formula. -/
@[simp] theorem closedHodgeHeatKernels_two {t : ℝ} (ht : 0 < t) (x y : M) :
    (closedHodgeHeatKernels W g o).G₂ t x y = Analysis.twoFormHeatKernel g o t ht x y := by
  simp [closedHodgeHeatKernels, ht]
  rfl

/-- The three-form component is conjugate to the actual one-form heat kernel. -/
@[simp] theorem closedHodgeHeatKernels_three {t : ℝ} (ht : 0 < t) (x y : M) :
    (closedHodgeHeatKernels W g o).G₃ t x y =
      (W.opFibre (metricHodgeStarOneForm g o).toLinearMap x).comp
        ((oneFormHeatKernel g o t ht x y).comp
          (W.opFibre (metricHodgeStarOneForm g o).symm.toLinearMap y)) := by
  simp [closedHodgeHeatKernels, ht]

/-- The top-degree component is conjugate to the actual scalar heat kernel. -/
@[simp] theorem closedHodgeHeatKernels_four {t : ℝ} (ht : 0 < t) (x y : M) :
    (closedHodgeHeatKernels W g o).G₄ t x y =
      (W.opFibre (metricHodgeStarZeroFormEquiv4 g o).toLinearMap x).comp
        ((heatKernel g t x y • ContinuousLinearMap.id ℝ (E4 [⋀^Fin 0]→L[ℝ] ℝ)).comp
          (W.opFibre (metricHodgeStarZeroFormEquiv4 g o).symm.toLinearMap y)) := by
  simp [closedHodgeHeatKernels, ht]

/-- Every component uses the same zero extension at nonpositive times. -/
theorem closedHodgeHeatKernels_eq_zero {t : ℝ} (ht : t ≤ 0) (x y : M) :
    (closedHodgeHeatKernels W g o).G₀ t x y = 0 ∧
    (closedHodgeHeatKernels W g o).G₁ t x y = 0 ∧
    (closedHodgeHeatKernels W g o).G₂ t x y = 0 ∧
    (closedHodgeHeatKernels W g o).G₃ t x y = 0 ∧
    (closedHodgeHeatKernels W g o).G₄ t x y = 0 := by
  simp [closedHodgeHeatKernels, not_lt.mpr ht]

end IndexTheory.A4Geom
