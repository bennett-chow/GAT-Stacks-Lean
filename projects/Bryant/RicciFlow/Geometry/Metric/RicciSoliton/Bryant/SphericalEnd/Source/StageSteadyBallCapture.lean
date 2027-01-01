/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ParabolicStageComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalSourceIntervals
import RicciFlow.Bamler.Regularity.CurvatureRadiusCylinder

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StageCurvatureTest
import DifferentialGeometry.Geometry.Comparison.BallCapture

/-! # Coverage of a fixed steady ball by the original closed marked ball -/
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

open DifferentialGeometry.PDE.RicciFlow
namespace AnchoredBlowdownStage
section Single
variable {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {x : M} {b : P.times} {q : P.flow.Slice b} {d : ℝ≥0} {hd : 0 < (d : ℝ)}
    {u T ε : ℝ} {order : ℕ} (A : AnchoredBlowdownStage (g := g) hdom t p l x b q d hd u T ε order)

theorem metricAtSecondTime_clock : A.metricAtSecondTime hdom (A.markedClock hdom) =
    scaleMetric ((d : ℝ)^2) (sq_pos_of_pos hd) (A.slab.metric A.stage A.slice) := by
  change scaleMetric _ _ (A.slab.metric A.stage ((b : ℝ) + _ / _)) = _
  congr 2
  dsimp only [markedClock]
  field_simp [(sq_pos_of_pos hd).ne']
  ring

/-- The two-times-expanded original closed ball contains the inverse marked images
of the entire steady ball, including its boundary, in the same length dilation. -/
theorem contains_steady_ball (R : ℝ) (hR : 0 ≤ R) (hT : 2 * (R + 1) ≤ A.radius + T)
    (hε : ε ≤ 1 / 2) [T2Space M] :
    riemannianClosedBallOf (scaleMetric ((d : ℝ)^2) (sq_pos_of_pos hd) g) x R ⊆
      A.comparison '' riemannianClosedBallOf (A.metricAtSecondTime hdom (A.markedClock hdom))
        A.mark (2 * (R + 1)) := by
  let G := scaleMetric ((d : ℝ)^2) (sq_pos_of_pos hd) (A.slab.metric A.stage A.slice)
  let L := scaleMetric ((d : ℝ)^2) (sq_pos_of_pos hd) g
  let D := 2 * (R + 1)
  have hD : 0 < D := by dsimp [D]; linarith
  have hsub : riemannianClosedBallOf G A.mark D ⊆ riemannianClosedBallOf G A.mark (A.radius+T) :=
    fun _ hz => hz.trans (ENNReal.ofReal_le_ofReal hT)
  obtain ⟨hsrc, ⟨H⟩⟩ := A.control
  have hc := DifferentialGeometry.PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower
    G L A.comparison A.mark hD (by norm_num : (0 : ℝ) < 2)
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf G A.mark D).isCompact
    (hsub.trans hsrc) (fun z hz v => by
      have hi := (tensor_apply_bounds_of_metricTensorErrorNorm_le H.pullback G
        (H.c0_small z (hsub hz)) v).1
      have heq := H.pullback_apply z (hsub hz) (fun _ => v)
      change (1-ε) * G.inner z v v ≤ H.pullback z (fun _ => v) at hi
      rw [heq] at hi
      have hpos := metric_inner_self_nonneg G z v
      nlinarith only [hi, mul_nonneg (sub_nonneg.mpr hε) hpos, hpos])
  rw [A.comparison_mark] at hc
  rw [A.metricAtSecondTime_clock hdom]
  apply Subset.trans _ hc
  intro y hy
  change riemannianEDistOf L x y < ENNReal.ofReal (D/2)
  exact hy.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR |>.mpr (by dsimp [D]; linarith))

end Single
end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
