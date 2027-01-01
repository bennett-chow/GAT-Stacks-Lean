/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredBlowdownSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ParabolicHeatCenterStage
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedParabolic
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CanonicalPhysicalFlows

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StageClosedBallJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StageSteadyBallCapture
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ParabolicStageComparison

/-! # All-order ambient curvature bounds on a true fixed steady ball and time buffer -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    {g : SmoothRiemannianMetric I₄ M} {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hdom : Iio (0 : ℝ) ⊆ P.times)

attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact


open Bamler.MetricFlowPair DifferentialGeometry.CheegerGromovCompactness
open Metric DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩




open RicciFlow.Analysis.Heat.Evolving.Pseudolocality

namespace AnchoredBlowdownStage
variable {hdom} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
  [∀ n, NeZero (l n)] {x₀ : ℕ → M} {b : P.times} {q : P.flow.Slice b}
  {d : ℕ → ℝ≥0} [∀ n, NeZero (d n)] {hd : ∀ n, 0 < (d n : ℝ)} {u : ℝ}
  {T ε : ℕ → ℝ} {order : ℕ → ℕ}
  (A : ∀ n, AnchoredBlowdownStage (g := g) hdom t p l (x₀ n) b q
    (d n) (hd n) u (T n) (ε n) (order n))
  {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (htan : P.IsTangentFlowAlong b q Q d) (hT : Tendsto T atTop atTop)
  (hε : Tendsto ε atTop (𝓝 0))
  (hzero : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0))

local notation "R" => physicalSequence A htan hT hε hzero

variable [T3Space M] [SigmaCompactSpace M] {f : C^∞⟮I₄, M; ℝ⟯} (H : SmoothCylindricalModel g f)

include htan hT hε hzero in
/-- A radius test only at order zero on the closed marked ball gives a common
two-sided time buffer on the original steady ball. For every fixed curvature
order the genuine dilated steady derivatives are bounded there on late stages. -/
theorem steady_jets_of_ball_radius {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) (hu : u < 0)
    (ho : Tendsto order atTop atTop) (K : ℕ → Set M)
    (htrack : ∀ n, (A n).TracksPhysicalCurvature H hdom (K n))
    (hradius : ∀ᶠ n in atTop, (A n).HasBallCurvatureRadius hdom (2 * (D + 1)) a) :
    letI := H.connected
    let G := canonicalMetricFamily g (-f) 0 H.complete H.steady
    ∃ δ > (0:ℝ), ∃ C : ℕ → ℝ, ∀ j, ∀ᶠ n in atTop,
      ∀ y ∈ riemannianClosedBallOf (scaleMetric ((d n : ℝ)^2) (sq_pos_of_pos (hd n)) g) (x₀ n) D,
      ∀ t : ℝ, |t| ≤ δ → curvDerivNorm j (scaleMetric ((d n : ℝ)^2) (sq_pos_of_pos (hd n))
        (G (t/(d n : ℝ)^2))) y ≤ C j := by
  let := H.connected
  intro G
  obtain ⟨δ, hδ, hδ₁, hδu, C, hclosed⟩ :=
    closed_jets_of_ball_radius A ha hu hT hε hradius
  refine ⟨δ, hδ, fun j => C j + 1, ?_⟩
  intro j
  have hclock := tendsto_sliceTime A hε
  filter_upwards [hclosed, hT.eventually_gt_atTop (2*(D+1)+2-u),
    hε.eventually_lt_const (by positivity : (0:ℝ) < 1/2),
    hε.eventually_lt_const (show 0 < -u/4 by linarith), ho.eventually_ge_atTop j,
    hclock.eventually_const_lt (show u-1 < u by linarith)] with n hn hTn hε₁ hεu hjo hsn
  intro y hy t ht
  let I := A n
  let s := sliceTime A n
  let c := (d n : ℝ)^2
  have hc : 0 < c := sq_pos_of_pos (hd n)
  have hsrcR : 2*(D+1) ≤ I.radius+T n := by linarith only [hTn, I.radius_pos, hu]
  have hcov := I.contains_steady_ball hdom D hD hsrcR hε₁.le
  obtain ⟨z,hz,hyz⟩ := hcov hy
  let J := riemannianClosedBallOf (I.slab.metric I.stage I.slice) I.mark ((I.radius+T n)/(d n : ℝ))
  have hz₀ : z ∈ J := by
    have hbig : z ∈ riemannianClosedBallOf (I.metricAtSecondTime hdom (I.markedClock hdom))
        I.mark (I.radius+T n) := hz.trans (ENNReal.ofReal_le_ofReal hsrcR)
    rw [I.metricAtSecondTime_clock hdom] at hbig
    have he := riemannianClosedBallOf_scaleMetric ((d n : ℝ)^2) hc
      (I.slab.metric I.stage I.slice) I.mark ((I.radius+T n)/(d n : ℝ))
    rw [Real.sqrt_sq (hd n).le, mul_div_cancel₀ _ (hd n).ne'] at he
    unfold J
    rw [← he]
    exact hbig
  have hε₀ : 0 < ε n := (Classical.choice I.control.2).eps_pos
  have hcomp := scaled_curvature_tracking A htan hT hε hzero H K htrack n hε₀
  have hgood := (hcomp.1 z hz₀).2
  have hst : s < u := I.slice_time.2
  have ht₁ := (abs_le.mp ht).1
  have ht₂ := (abs_le.mp ht).2
  have htime : s+t ∈ Icc (-(T n)) (-(ε n)) := by
    change u-1 < s at hsn
    exact ⟨by linarith only [hTn, hD, hδ₁, ht₁, hsn],
      by linarith only [hεu, hu, hst, hδu, ht₂]⟩
  have hcmp := hgood (s+t) htime j hjo
  have hclose := hn z hz (s+t) (by change |s+t-s| ≤ δ; simpa only [add_sub_cancel_left] using ht) j
  rw [physicalMetric_eq_stage A htan hT hε hzero n] at hcmp
  change |curvDerivNorm j (I.metricAtSecondTime hdom (s+t)) z -
    curvDerivNorm j (scaleMetric c hc (G ((s+t-s)/c))) (I.comparison z)| < ε n at hcmp
  rw [hyz, add_sub_cancel_left] at hcmp
  linarith only [(abs_lt.mp hcmp).1, hclose, hε₁]

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
