/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HeatPowerEnergy

/-! # Exact square-energy dissipation for an original-band heat solution -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual conjugate second moment dissipates twice the gradient
energy. Only the interior heat equation is required; the original closed
band, both endpoint traces and coincident endpoints are retained. -/
theorem conjugate_heat_square_energy
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hheat : ∀ t ∈ Ioo s d, ∀ x, HasDerivAt (fun r => u r x)
      (sliceLaplacian g t (u t) x) t) :
    (∫ x, u d x ^ 2 ∂conjugateKernelMeasure g K T p d) +
      2 * (∫ t in s..d, ∫ x, normGradSqFun (g t) (u t) x
        ∂conjugateKernelMeasure g K T p t) =
      ∫ x, u s x ^ 2 ∂conjugateKernelMeasure g K T p s := by
  simpa using conjugate_heat_pow_add_two_energy hK hg has hsd hdT.le hTb p u hu hheat 0

end RicciFlow.Analysis.Heat.Evolving
