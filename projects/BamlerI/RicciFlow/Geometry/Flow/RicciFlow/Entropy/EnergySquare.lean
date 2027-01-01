/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityFunctionals
/-! # Actual Perelman energy controlled by its Ricci-Hessian square -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
namespace DifferentialGeometry.PDE.RicciFlow.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- The actual integrated Ricci-Hessian square controls the square of the
Perelman energy. The proof uses an optimal metric shift and actual mass one. -/
theorem densityPerelmanEnergy_sq_le_ricciHessian
    (g : SmoothRiemannianMetric I M) {tau : ℝ} (htau : 0 < tau)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hn : 0 < Module.finrank ℝ E)
    (hmass : (∫ x, u x ∂riemannianVolumeMeasure I M g) = 1) :
    let f := perelmanPotential (Module.finrank ℝ E) tau u
    let hf := perelmanPotential_contMDiff (Module.finrank ℝ E) htau hu hpos
    densityPerelmanEnergy g tau u ^ 2 ≤ (Module.finrank ℝ E : ℝ) *
      (∫ x, u x * normSq0S g x 2
        (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x)
        ∂riemannianVolumeMeasure I M g) := by
  dsimp only
  let n : ℝ := Module.finrank ℝ E
  let F := densityPerelmanEnergy g tau u
  have hnpos : 0 < n := by dsimp [n]; exact_mod_cast hn
  have h := integral_density_ricciHessian_shift g htau hu hpos (F / n)
  dsimp only at h
  rw [hmass, mul_one] at h
  change (∫ x, u x * normSq0S g x 2
      (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g)
        (perelmanPotential (Module.finrank ℝ E) tau u)
        (perelmanPotential_contMDiff (Module.finrank ℝ E) htau hu hpos) x -
          (F / n) • metricTensor0S g x) ∂riemannianVolumeMeasure I M g) =
    (∫ x, u x * normSq0S g x 2
      (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g)
        (perelmanPotential (Module.finrank ℝ E) tau u)
        (perelmanPotential_contMDiff (Module.finrank ℝ E) htau hu hpos) x)
        ∂riemannianVolumeMeasure I M g) - 2 * (F / n) * F + (F / n)^2 * n at h
  have hnonneg : 0 ≤ ∫ x, u x * normSq0S g x 2
      (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g)
        (perelmanPotential (Module.finrank ℝ E) tau u)
        (perelmanPotential_contMDiff (Module.finrank ℝ E) htau hu hpos) x -
          (F / n) • metricTensor0S g x) ∂riemannianVolumeMeasure I M g :=
    integral_nonneg (fun x => mul_nonneg (hpos x).le (normSq0S_nonneg _ _ _ _))
  rw [h] at hnonneg
  have hmul := mul_nonneg hnpos.le hnonneg
  have he : n * (2 * (F / n) * F) - n * ((F / n)^2 * n) = F^2 := by
    field_simp [hnpos.ne']
    ring
  change F^2 ≤ n * _
  nlinarith
end DifferentialGeometry.PDE.RicciFlow.Entropy
