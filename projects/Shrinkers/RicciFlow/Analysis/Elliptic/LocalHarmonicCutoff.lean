/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.AffineCutoffProfile
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Bundle.FiberBundleHausdorff

/-! # The actual compact distance cutoff for the local harmonic estimate -/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.CutoffProfile
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Elliptic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- One on the radius-r ball and zero outside radius 3r/2. Truncation handles
infinite distances without a connectedness hypothesis. -/
def localHarmonicCutoff (g : SmoothRiemannianMetric I M) (o : M) (r : ℝ) (y : M) : ℝ :=
  value (2 / r * ENNReal.truncateToReal (ENNReal.ofReal (2 * r))
    (riemannianEDistOf g o y) - 1)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The actual cutoff takes values in the unit interval. -/
theorem localHarmonicCutoff_mem_Icc (g : SmoothRiemannianMetric I M) (o y : M) (r : ℝ) :
    localHarmonicCutoff g o r y ∈ Icc (0 : ℝ) 1 := mem_Icc _

/-- Continuity holds on every component, including at infinite distances. -/
theorem continuous_localHarmonicCutoff (g : SmoothRiemannianMetric I M) (o : M) (r : ℝ) :
    Continuous (localHarmonicCutoff g o r) := by
  have hd := DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g o
  exact contDiff.continuous.comp ((continuous_const.mul
    ((ENNReal.continuous_truncateToReal ENNReal.ofReal_ne_top).comp hd)).sub continuous_const)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- On the twice-radius ball this is exactly the profile of finite distance. -/
theorem localHarmonicCutoff_eq_profile (g : SmoothRiemannianMetric I M) (o y : M) (r : ℝ)
    (hy : riemannianEDistOf g o y ≤ ENNReal.ofReal (2 * r)) :
    localHarmonicCutoff g o r y = value (2 / r * (riemannianEDistOf g o y).toReal - 1) := by
  unfold localHarmonicCutoff
  rw [ENNReal.truncateToReal_eq_toReal ENNReal.ofReal_ne_top hy]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The actual cutoff equals one on the closed radius-r ball. -/
theorem localHarmonicCutoff_eq_one (g : SmoothRiemannianMetric I M) (o y : M)
    {r : ℝ} (hr : 0 < r) (hy : riemannianEDistOf g o y ≤ ENNReal.ofReal r) :
    localHarmonicCutoff g o r y = 1 := by
  have hle : ENNReal.ofReal r ≤ ENNReal.ofReal (2 * r) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hm := ENNReal.monotone_truncateToReal (t := ENNReal.ofReal (2 * r))
    ENNReal.ofReal_ne_top hy
  rw [ENNReal.truncateToReal_eq_toReal ENNReal.ofReal_ne_top hle,
    ENNReal.toReal_ofReal hr.le] at hm
  apply one_of_le_one
  have hh := mul_le_mul_of_nonneg_left hm (div_nonneg (by norm_num : (0:ℝ) ≤ 2) hr.le)
  have heq : (2 / r) * r = 2 := by field_simp
  rw [heq] at hh
  linarith

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The actual cutoff vanishes at and beyond radius 3r/2. -/
theorem localHarmonicCutoff_eq_zero (g : SmoothRiemannianMetric I M) (o y : M)
    {r : ℝ} (hr : 0 < r) (hy : ENNReal.ofReal (3 * r / 2) ≤ riemannianEDistOf g o y) :
    localHarmonicCutoff g o r y = 0 := by
  have hle : ENNReal.ofReal (3 * r / 2) ≤ ENNReal.ofReal (2 * r) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hm := ENNReal.monotone_truncateToReal (t := ENNReal.ofReal (2 * r))
    ENNReal.ofReal_ne_top hy
  rw [ENNReal.truncateToReal_eq_toReal ENNReal.ofReal_ne_top hle,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * r / 2)] at hm
  apply zero_of_two_le
  have hh := mul_le_mul_of_nonneg_left hm (div_nonneg (by norm_num : (0:ℝ) ≤ 2) hr.le)
  have heq : (2 / r) * (3 * r / 2) = 3 := by field_simp
  rw [heq] at hh
  linarith

/-- The support lies in the closed radius-3r/2 ball. -/
theorem localHarmonicCutoff_tsupport_subset (g : SmoothRiemannianMetric I M) (o : M)
    {r : ℝ} (hr : 0 < r) :
    tsupport (localHarmonicCutoff g o r) ⊆ riemannianClosedBallOf g o (3 * r / 2) := by
  apply closure_minimal _ (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf
    g o (3 * r / 2))
  intro y hy
  by_contra hn
  exact hy (localHarmonicCutoff_eq_zero g o y hr (le_of_not_ge hn))

/-- Completeness supplies compact support for the actual distance cutoff. -/
theorem localHarmonicCutoff_hasCompactSupport [SigmaCompactSpace M]
    [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g) (o : M)
    {r : ℝ} (hr : 0 < r) : HasCompactSupport (localHarmonicCutoff g o r) := by
  exact (hc.closedEBall_isCompact o (3 * r / 2)).of_isClosed_subset
    (isClosed_tsupport _) (localHarmonicCutoff_tsupport_subset g o hr)

end RicciFlow.Analysis.Elliptic
