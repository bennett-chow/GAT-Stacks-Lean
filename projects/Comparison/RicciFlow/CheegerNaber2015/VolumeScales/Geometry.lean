/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.Geometry.Comparison.BishopGromov
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bishop–Gromov comparison and the logarithmic volume ratio

The ball and its volume both come from the same smooth Riemannian metric.
-/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open BonnetMyers
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Negative logarithm of the actual ball volume divided by the space-form model
volume of sectional curvature `-δ`, as in Cheeger–Naber (8.5). -/
def logVolumeRatio (g : SmoothRiemannianMetric I M) (δ : ℝ) (x : M) (r : ℝ) : ℝ :=
  -Real.log ((riemannianVolumeMeasure I M g).real (riemannianBallOf g x r) /
    modelVolume (-δ) (Module.finrank ℝ E) r)

private lemma modelVolume_pos_neg {δ r : ℝ} {n : ℕ} (hn : 1 ≤ n) (hδ : 0 ≤ δ)
    (hr : 0 < r) : 0 < modelVolume (-δ) n r :=
  modelVolume_pos hn hr ⟨hr.le, fun h => (not_lt_of_ge (neg_nonpos.mpr hδ) h).elim⟩

omit [ConnectedSpace M] in
/-- A positive-radius ball has positive real Riemannian volume on a complete manifold. -/
theorem riemannianBall_volume_real_pos (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (x : M) {r : ℝ} (hr : 0 < r) :
    0 < (riemannianVolumeMeasure I M g).real (riemannianBallOf g x r) := by
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hopen : IsOpen (riemannianBallOf g x r) :=
    isOpen_lt (continuous_riemannianEDist g x) continuous_const
  have h0 : μ (riemannianBallOf g x r) ≠ 0 := by
    apply hopen.measure_ne_zero μ
    refine ⟨x, ?_⟩
    change riemannianEDistOf g x x < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hsub : riemannianBallOf g x r ⊆ riemannianClosedBallOf g x r :=
    fun y hy => (show riemannianEDistOf g x y < ENNReal.ofReal r from hy).le
  have hfin : μ (riemannianBallOf g x r) < ⊤ :=
    (measure_mono hsub).trans_lt (hg.closedEBall_isCompact x r).measure_lt_top
  exact ENNReal.toReal_pos h0 hfin.ne

/-- Bishop–Gromov monotonicity for the negative log ratio on all positive radii. -/
theorem logVolumeRatio_monotoneOn (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {δ : ℝ} (hδ : 0 ≤ δ)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)))
    (x : M) : MonotoneOn (logVolumeRatio g δ x) (Ioi 0) := by
  intro r hr R hR hrR
  have hn : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hm := modelVolume_pos_neg hn hδ hr
  have hM := modelVolume_pos_neg hn hδ hR
  have hcomp := riemannianBallOf_volume_model_comparison g hg (-δ) hRic x hr hrR
    (fun h => (not_lt_of_ge (neg_nonpos.mpr hδ) h).elim)
  have hsmall := riemannianBallOf_volume_model_comparison g hg (-δ) hRic x hr le_rfl
    (fun h => (not_lt_of_ge (neg_nonpos.mpr hδ) h).elim)
  have hratio := ENNReal.toReal_mono
    (ENNReal.div_ne_top (hsmall.2.trans_lt ENNReal.ofReal_lt_top).ne
      (ENNReal.ofReal_pos.mpr hm).ne') hcomp.1
  rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_ofReal hm.le,
    ENNReal.toReal_ofReal hM.le] at hratio
  exact neg_le_neg (Real.log_le_log (div_pos (riemannianBall_volume_real_pos g hg x hR) hM) hratio)

/-- The absolute Bishop upper bound makes the logarithmic volume ratio nonnegative. -/
theorem logVolumeRatio_nonneg (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {δ : ℝ} (hδ : 0 ≤ δ)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)))
    (x : M) {r : ℝ} (hr : 0 < r) : 0 ≤ logVolumeRatio g δ x r := by
  have hM := modelVolume_pos_neg (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))) hδ hr
  have hcomp := (riemannianBallOf_volume_model_comparison g hg (-δ) hRic x hr le_rfl
    (fun h => (not_lt_of_ge (neg_nonpos.mpr hδ) h).elim)).2
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomp
  rw [ENNReal.toReal_ofReal hM.le] at hle
  apply neg_nonneg.mpr
  apply Real.log_nonpos (div_nonneg measureReal_nonneg hM.le)
  exact (div_le_one hM).mpr hle

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
