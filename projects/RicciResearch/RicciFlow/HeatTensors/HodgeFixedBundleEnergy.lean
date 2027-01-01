/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeFixedBundleKernel
import RicciFlow.HeatTensors.HodgeKernelEnergy
import RicciFlow.HeatTensors.HodgeSmoothEnergy

/-! The actual energy form equals the normalized-kernel Gram tensor in
the constructed fixed bundle, with its terminal fiber metric. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open RicciFlow.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff InnerProductSpace

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)
  {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K)

/-- The tensor in the fixed-bundle construction is exactly the original
analytic energy form on source tangent vectors. The isometric gauge has
no effect on its pointwise Gram integrand. -/
theorem hodgeHeatEnergyForm_eq_fixedBundleAdjoint (x : M) (v w : TangentSpace I x) :
    hodgeHeatEnergyForm g hst hg hflow hK x v w =
      ∫ y, inner0S (g t) y 1
        (oneFormHeatFixedBundleNormalizedKernelAdjoint g hst hg hflow hK x y
          (dualToCotangent (tangentFlatLinear (g t) x v)))
        (oneFormHeatFixedBundleNormalizedKernelAdjoint g hst hg hflow hK x y
          (dualToCotangent (tangentFlatLinear (g t) x w)))
        ∂conjugateKernelMeasure g K t x s := by
  simp only [oneFormHeatFixedBundleAdjoint_gram]
  exact hodgeHeatEnergyForm_eq_normalizedKernelAdjoint g hst hg hflow hK x v w

end RicciFlow.HeatTensors
