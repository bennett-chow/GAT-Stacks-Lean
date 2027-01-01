/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.KernelProfile
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.Analysis.Heat.Evolving.CompactKernel

/-!
# Gaussian profiles of the constructed Ricci-flow kernel

The regular-time hypothesis supplies metric smoothness on the closed slab,
and the proved constructor chooses one kernel before the poles and times.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The canonical Ricci-flow kernel has a smooth, quantitatively Lipschitz
Gaussian profile, with no kernel or analytic estimate supplied by the caller. -/
theorem compactHeatKernel_gaussian_profile
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hD : Icc a b ⊆ D.regular) :
    let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hD
    let K := compactHeatKernel S.base.metric hab hg
    ∀ (s t : ℝ), a ≤ s → s < t → t ≤ b →
      ∀ (Rmin : ℝ), (∀ z, Rmin ≤ metricScalarAt (S.base.metric s) z) →
      ∀ y, ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w ∧ (∀ x, 1 ≤ w x) ∧
        (∀ x z, edist (w x) (w z) ≤
          (kernelProfileLipschitz (Module.finrank ℝ E) (t - s) Rmin : ℝ≥0∞) *
            riemannianEDistOf (S.base.metric t) x z) ∧
        ∀ x, K x t y s =
          Real.exp (kernelProfileLogFactor (Module.finrank ℝ E) (t - s) Rmin) *
            Real.exp (-(w x) ^ 2 - pointedNashEntropy S.base.metric K s t x) := by
  let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hD
  have hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
  dsimp only
  intro s t has hst htb Rmin hR y
  exact kernel_eq_gaussian_profile S hS hK hg (Ioo_subset_Icc_self.trans hD)
    (hD.trans D.regular_subset) has hst htb (Nat.pos_of_ne_zero (NeZero.ne _)) Rmin hR y

end RicciFlow.Bamler.Structure
