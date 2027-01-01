/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.EntropySource

/-! # Absolute entropy source control -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Geometry.Flow RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- A positive time lower bound and a scalar-curvature bound control the
actual entropy source by density and Fisher density. -/
theorem abs_sliceEntropySource_le
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {τ δ B D : ℝ}
    (hδ : 0 < δ) (hδτ : δ ≤ τ) (hB : 0 ≤ B) (x : M)
    (hp : 0 < u x) (huD : u x ≤ D)
    (hED : g.inner x (gradientFun g u x) (gradientFun g u x) / u x ≤ D)
    (hR : |metricScalarAt g x| ≤ B) :
    |sliceEntropySource g u τ x| ≤
      (1 + B + (Module.finrank ℝ E : ℝ) / (2 * δ)) * D := by
  have hτ : 0 < τ := hδ.trans_le hδτ
  have hE : 0 ≤ g.inner x (gradientFun g u x) (gradientFun g u x) / u x :=
    div_nonneg (metric_inner_self_nonneg g x _) hp.le
  have hN : 0 ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have hNt : 0 ≤ (Module.finrank ℝ E : ℝ) / (2 * τ) := by positivity
  have hNd : 0 ≤ (Module.finrank ℝ E : ℝ) / (2 * δ) := by positivity
  have hNtd : (Module.finrank ℝ E : ℝ) / (2 * τ) ≤
      (Module.finrank ℝ E : ℝ) / (2 * δ) :=
    div_le_div_of_nonneg_left hN (by positivity) (by linarith only [hδτ])
  have hRbound : |metricScalarAt g x * u x| ≤ B * D := by
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_mul hR huD hp.le hB
  have hNbound : |(Module.finrank ℝ E : ℝ) / (2 * τ) * u x| ≤
      (Module.finrank ℝ E : ℝ) / (2 * δ) * D := by
    rw [abs_of_nonneg (mul_nonneg hNt hp.le)]
    exact mul_le_mul hNtd huD hp.le hNd
  dsimp only [sliceEntropySource]
  calc
    _ ≤ |g.inner x (gradientFun g u x) (gradientFun g u x) / u x| +
        |metricScalarAt g x * u x| + |(Module.finrank ℝ E : ℝ) / (2 * τ) * u x| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ D + B * D + (Module.finrank ℝ E : ℝ) / (2 * δ) * D :=
      add_le_add (add_le_add (by simpa only [abs_of_nonneg hE] using hED) hRbound) hNbound
    _ = _ := by ring

end RicciFlow.Analysis.Entropy
