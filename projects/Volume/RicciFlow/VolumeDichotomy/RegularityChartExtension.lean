/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityChartEnergyCoordinate
import DifferentialGeometry.Analysis.Calculus.ContDiff.Support
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Slice-wise smooth chart extension without a coordinate moment

The fixed bump equals one on the inner ball. Thus its derivative contributes
nothing there, avoiding any use of an unproved local square moment.
-/
noncomputable section
open Set Filter Metric DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- A fixed genuine Euclidean bump extends each actual scalar slice. -/
def regularityChartExtension (α : M) {c : EuStd} (χ : ContDiffBump c)
    (u : M → ℝ) : EuStd → ℝ := fun z =>
  χ z * scalarOnE (I := 𝓘(ℝ, E)) α u ((toEuclidean (E := E)).symm z)

/-- Only individual spatial slice smoothness is required for the extension. -/
theorem regularityChartExtension_contDiff (α : M) {c : EuStd} (χ : ContDiffBump c)
    (hχ : ∀ z ∈ closedBall c χ.rOut,
      (toEuclidean (E := E)).symm z ∈ (extChartAt 𝓘(ℝ, E) α).target)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) :
    ContDiff ℝ (⊤ : ℕ∞) (regularityChartExtension α χ u) := by
  let U := (toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) α).target
  have hU : IsOpen U := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) α).preimage
    (toEuclidean (E := E)).symm.continuous
  have hs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : EuStd => scalarOnE (I := 𝓘(ℝ, E)) α u
        ((toEuclidean (E := E)).symm z)) U :=
    (scalarOnE_contDiffOn (I := 𝓘(ℝ, E)) α hu).comp
      (toEuclidean (E := E)).symm.contDiff.contDiffOn (fun _ hz => hz)
  apply (χ.contDiff.contDiffOn.mul hs).contDiff_of_tsupport_subset hU
  apply tsupport_mul_subset_left.trans
  rw [χ.tsupport_eq]
  exact hχ

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- On the inner ball the extension agrees as a germ with the literal chart
pullback, so all spatial derivatives there are unchanged. -/
theorem regularityChartExtension_eventuallyEq (α : M) {c z : EuStd} (χ : ContDiffBump c)
    (hz : z ∈ ball c χ.rIn) (u : M → ℝ) :
    regularityChartExtension α χ u =ᶠ[𝓝 z]
      fun y => scalarOnE (I := 𝓘(ℝ, E)) α u ((toEuclidean (E := E)).symm y) := by
  filter_upwards [χ.eventuallyEq_one_of_mem_ball hz] with y hy
  simp only [regularityChartExtension, hy, Pi.one_apply, one_mul]

/-- The actual derivative of the smooth extension on the inner ball is paid
by physical gradient energy, without a bump-gradient or scalar-value error. -/
theorem regularityChartExtension_derivative_energy (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (α : M) {c z : EuStd} (χ : ContDiffBump c) (hz : z ∈ ball c χ.rIn)
    (hzt : (toEuclidean (E := E)).symm z ∈ (extChartAt 𝓘(ℝ, E) α).target)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) :
    ‖fderiv ℝ (regularityChartExtension α χ u) z‖^2 ≤
      normGradSqFun g u ((extChartAt 𝓘(ℝ, E) α).symm ((toEuclidean (E := E)).symm z)) *
        ∑ i : Fin (Module.finrank ℝ E), chartGramMatrix g α
          ((extChartAt 𝓘(ℝ, E) α).symm ((toEuclidean (E := E)).symm z)) i i := by
  rw [(regularityChartExtension_eventuallyEq α χ hz u).fderiv_eq]
  exact euclidean_chart_derivative_sq_le_gradient_energy g α hu hzt

end RicciFlow.VolumeDichotomy
