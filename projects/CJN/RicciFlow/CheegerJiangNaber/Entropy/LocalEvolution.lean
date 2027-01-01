/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.CutoffEvolution
import RicciFlow.CheegerJiangNaber.Entropy.GradientCorrection

/-! Exact local-entropy differentiation with both source correction terms.
Integrability of the gradient correction at zero is retained explicitly. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
  {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact derivative of the local entropy defined in Definition 4.20.
The boundary term is explicit; its Gaussian estimate remains a separate goal. -/
theorem PositiveHeatKernel.localPointedEntropy_hasDerivAt (K : PositiveHeatKernel g)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (C : ℝ) (x : M)
    (hInt : IntervalIntegrable (fun s => 4 * s * ((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2 *
      localizedGradientEnergy g (Module.finrank ℝ E) K.density φ s x) volume 0 t) :
    let n := Module.finrank ℝ E
    HasDerivAt (fun s => localPointedEntropy g n K.density φ δ C s x)
      ((∫ y, pointedEntropyDensity g n K.density t x y * laplacian (LeviCivita g) g φ y
          ∂kernelMeasure g K.density t x) -
        2 * t * ∫ y, entropyDissipation g n K.density t x y * φ y
          ∂kernelMeasure g K.density t x -
        4 * t * ((n : ℝ) - 1) * δ ^ 2 * localizedGradientEnergy g n K.density φ t x -
        C * δ ^ 2 * Real.exp (-1 / (100 * δ ^ 2 * t))) t := by
  exact ((K.cutoffEntropy_hasDerivAt hφ hc ht x).sub
    (K.hasDerivAt_gradientCorrection _ hφ hc δ ht x hInt)).sub
    (hasDerivAt_entropyBoundaryCorrection hδ ht C)

end CheegerJiangNaber
