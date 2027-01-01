/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashSourceConstants
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Geometry.Flow.RicciFlow.ScalarFactorInterval

/-!
# Entropy-normalized kernel bounds from actual interval geometry

Bamler I, arXiv:2008.07093v3, Theorem 7.1 (`Thm_HK_Linfty_bound`).
Both the general scalar coefficient and its printed polynomial choice use
the same original kernel on the exact admitted window. Actual Ricci geometry
supplies every analytic solution and endpoint metric regularity input.
The stronger initial-slice scalar variants remain separately public.
-/

set_option autoImplicit false
noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The initial-slice scalar bound yields the universal estimate for the
same full original kernel. No separate metric regularity or solution
certificate is supplied. -/
theorem kernel_le_entropy_normalized_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) (x y : M) :
    K x t y s ≤
      kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (t - s))) /
        (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-pointedNashEntropy g K s t x) := by
  let D := RealTimeInterval.closed s t hst.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hst (fun _ h => h)
  have hg : MetricFamilyLocallySmoothOn g s t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  exact kernel_le_entropy_normalized S hS (hK s t hst hwindow) hg
    (fun _ h => h) (fun _ h => h) le_rfl hst le_rfl hn Rmin hR x y

/-- The first bound of Theorem 7.1 under its printed scalar lower bound
on the whole admitted slab, with the original entropy reference `s`. -/
theorem kernel_le_entropy_normalized_of_scalar_lower_slab_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ q ∈ Icc s t, ∀ y, Rmin ≤ metricScalarAt (g q) y) (x y : M) :
    K x t y s ≤
      kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (t - s))) /
        (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-pointedNashEntropy g K s t x) :=
  kernel_le_entropy_normalized_on hflow hK hst hwindow hn Rmin
    (hR s ⟨le_rfl, hst.le⟩) x y

/-- The polynomial scalar dependence from an initial-slice lower bound
for the same original kernel and entropy. All constants are numerical
functions of dimension and the displayed scalar-time parameter. -/
theorem kernel_le_entropy_normalized_polynomial_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) (x y : M) :
    K x t y s ≤
      polynomialKernelBound (Module.finrank ℝ E) *
        ((Module.finrank ℝ E : ℝ) - Rmin * (t - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) /
          (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-pointedNashEntropy g K s t x) := by
  let D := RealTimeInterval.closed s t hst.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hst (fun _ h => h)
  have hg : MetricFamilyLocallySmoothOn g s t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  exact kernel_le_entropy_normalized_polynomial S hS (hK s t hst hwindow) hg
    (fun _ h => h) (fun _ h => h) le_rfl hst le_rfl hn Rmin hR x y

/-- The printed polynomial choice in Theorem 7.1, with scalar data on the
whole admitted slab. The original kernel and entropy reference are unchanged. -/
theorem kernel_le_entropy_normalized_polynomial_of_scalar_lower_slab_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ q ∈ Icc s t, ∀ y, Rmin ≤ metricScalarAt (g q) y) (x y : M) :
    K x t y s ≤
      polynomialKernelBound (Module.finrank ℝ E) *
        ((Module.finrank ℝ E : ℝ) - Rmin * (t - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) /
          (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-pointedNashEntropy g K s t x) :=
  kernel_le_entropy_normalized_polynomial_on hflow hK hst hwindow hn Rmin
    (hR s ⟨le_rfl, hst.le⟩) x y

/-- Theorem 7.1 with the continuous general coefficient, explicitly
normalized to be greater than one as in the source's constant convention. -/
theorem kernel_le_source_entropy_normalized_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ q ∈ Icc s t, ∀ y, Rmin ≤ metricScalarAt (g q) y) (x y : M) :
    K x t y s ≤
      sourceKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) /
        (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-pointedNashEntropy g K s t x) := by
  have h := kernel_le_entropy_normalized_of_scalar_lower_slab_on
    hflow hK hst hwindow hn Rmin hR x y
  have hC : kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (t - s))) ≤
      sourceKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) := by
    simpa only [neg_mul] using
      kernelBound_le_sourceKernelBound (Module.finrank ℝ E) (Rmin * (t - s))
  exact h.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hC (Real.rpow_nonneg (sub_pos.mpr hst).le _))
    (Real.exp_pos _).le)

/-- Theorem 7.1 with its polynomial choice, using a dimensional constant
greater than one. The full coefficient is continuous and greater than one
on the scalar lifespan range forced by the actual Ricci flow. -/
theorem kernel_le_source_entropy_normalized_polynomial_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ q ∈ Icc s t, ∀ y, Rmin ≤ metricScalarAt (g q) y) (x y : M) :
    K x t y s ≤
      sourcePolynomialKernelBound (Module.finrank ℝ E) *
        ((Module.finrank ℝ E : ℝ) - Rmin * (t - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) /
          (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-pointedNashEntropy g K s t x) := by
  have h := kernel_le_entropy_normalized_polynomial_of_scalar_lower_slab_on
    hflow hK hst hwindow hn Rmin hR x y
  have hp := hflow.scalar_polynomial_factor_pos hst hwindow hn (hR s ⟨le_rfl, hst.le⟩)
  exact h.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (polynomialKernelBound_le_sourcePolynomialKernelBound (Module.finrank ℝ E))
      (Real.rpow_nonneg hp.le _)) (Real.rpow_nonneg (sub_pos.mpr hst).le _))
    (Real.exp_pos _).le)

end RicciFlow.Bamler.Entropy
