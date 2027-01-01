/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.UpperVolume
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-! # Upper slice volume from actual interval geometry

Bamler I, arXiv:2008.07093v3, Theorem 8.1 (`Thm_upper_volume_bound`).
The actual terminal ball and volume are bounded by the original-reference
entropy of the same original kernel. Actual Ricci evolution supplies the
analytic solution and endpoint regularity on the exact admitted window.
The scalar dependence occurs only in the prefactor; the coefficient of
the squared radius ratio depends only on dimension.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Volume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual Ricci evolution and an initial-slice scalar lower bound imply
the original-reference volume bound at every radius ratio at least one. -/
theorem volume_ball_le_entropy_of_initial_scalar_lower_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {t r A : ℝ} (hr : 0 < r) (hwindow : Icc (t - r ^ 2) t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (x : M) (hA : 1 ≤ A) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g (t - r ^ 2)) y) :
    (sliceVolume g t).real (riemannianBallOf (g t) x (A * r)) ≤
      upperVolumeConstant (Module.finrank ℝ E) (Rmin * r ^ 2) *
        Real.exp (pointedNashEntropy g K (t - r ^ 2) t x) *
        Real.exp (upperVolumeRadiusExponent (Module.finrank ℝ E) * A ^ 2) *
        r ^ Module.finrank ℝ E := by
  have hgap : t - r ^ 2 < t := by nlinarith [sq_pos_of_pos hr]
  let D := RealTimeInterval.closed (t - r ^ 2) t hgap.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hgap (fun _ h => h)
  have hg : MetricFamilyLocallySmoothOn g (t - r ^ 2) t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  exact volume_ball_le_entropy_of_initial_scalar_lower S hS (hK _ _ hgap hwindow) hg
    (fun _ h => h) (fun _ h => h) hr le_rfl le_rfl hn x hA Rmin hR

/-- The printed whole-slab scalar variant of Theorem 8.1, with both
physical time faces included and no extra past or future extension. -/
theorem volume_ball_le_entropy_of_scalar_lower_slab_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {t r A : ℝ} (hr : 0 < r) (hwindow : Icc (t - r ^ 2) t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (x : M) (hA : 1 ≤ A) (Rmin : ℝ)
    (hR : ∀ q ∈ Icc (t - r ^ 2) t, ∀ y, Rmin ≤ metricScalarAt (g q) y) :
    (sliceVolume g t).real (riemannianBallOf (g t) x (A * r)) ≤
      upperVolumeConstant (Module.finrank ℝ E) (Rmin * r ^ 2) *
        Real.exp (pointedNashEntropy g K (t - r ^ 2) t x) *
        Real.exp (upperVolumeRadiusExponent (Module.finrank ℝ E) * A ^ 2) *
        r ^ Module.finrank ℝ E :=
  volume_ball_le_entropy_of_initial_scalar_lower_on hflow hK hr hwindow hn x hA Rmin
    (hR _ ⟨le_rfl, sub_le_self _ (sq_nonneg r)⟩)

end RicciFlow.Bamler.Volume
