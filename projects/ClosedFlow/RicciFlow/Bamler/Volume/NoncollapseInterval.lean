/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.Noncollapse
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-!
# Scalar-controlled noncollapse from actual interval geometry

Bamler I, arXiv:2008.07093v3, Theorem 6.1 (`Thm_NLC`), on an
admitted original time window. Actual Ricci geometry produces every
analytic solution and metric regularity input. The supplied original
kernel is retained on the exact closed restriction.

The dimensional coefficient is independent of all geometric data.
Positive dimension and the connected boundaryless manifold convention
remain explicit; no zero-dimensional kernel construction is asserted.
-/

set_option autoImplicit false
noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Volume

/-- The explicit dimensional coefficient obeys the source's
small-constant convention in every natural dimension. -/
theorem noncollapseVolumeConstant_lt_one (n : ℕ) :
    noncollapseVolumeConstant n < 1 := by
  have hlog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hloss : 0 < noncollapseLogLoss n := by
    unfold noncollapseLogLoss
    positivity
  have hexp : Real.exp (-noncollapseLogLoss n / 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith only [hloss])
  have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  exact (div_lt_one (by positivity : 0 < (2 : ℝ) ^ n)).mpr
    (hexp.trans_le hpow)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual Ricci geometry on the original time set gives the source
noncollapse bound on every admitted one-radius past window. Only the
terminal ball's scalar upper bound is an estimated premise. There is
no separately supplied solution contract or metric regularity input. -/
theorem volume_ball_ge_entropy_of_scalar_le_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {t r : ℝ} (hr : 0 < r) (hwindow : Icc (t - r ^ 2) t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (x : M)
    (hR : ∀ y ∈ riemannianBallOf (g t) x r,
      metricScalarAt (g t) y ≤ r⁻¹ ^ 2) :
    noncollapseVolumeConstant (Module.finrank ℝ E) *
      Real.exp (pointedNashEntropy g K (t - r ^ 2) t x) *
        r ^ Module.finrank ℝ E ≤
      (sliceVolume g t).real (riemannianBallOf (g t) x r) := by
  have hgap : t - r ^ 2 < t := by nlinarith [sq_pos_of_pos hr]
  let D := RealTimeInterval.closed (t - r ^ 2) t hgap.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hgap
      (fun _ ht => ht)
  have hg : MetricFamilyLocallySmoothOn g (t - r ^ 2) t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  have hKclosed : IsEvolvingHeatKernel g (t - r ^ 2) t K :=
    hK _ _ hgap hwindow
  exact volume_ball_ge_entropy_of_scalar_le S hS hKclosed hg
    (fun _ ht => ht) (fun _ ht => ht) hr le_rfl le_rfl hn x hR

end RicciFlow.Bamler.Volume
