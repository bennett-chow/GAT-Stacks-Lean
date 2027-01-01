/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedAnchoredRound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalProductCharts

/-! # Calibrated section charts on the entropy-tested physical sequence -/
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
  {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "V" => ofConjugateHeatFlowSupport μ
variable (htan : P.IsTangentFlowAlong b q (ofConjugateHeatFlowSupport μ) d)
  (hT : Tendsto T atTop atTop)
  (hε : Tendsto ε atTop (𝓝 0)) (hzero : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0))
  [T3Space M] [SigmaCompactSpace M] {f : C^∞⟮I₄, M; ℝ⟯} (H : SmoothCylindricalModel g f)

/-- The charts use exactly the stage numbering and original doubly rescaled
tensors of the physical tangent sequence. The compact sections retain their
global link marking. -/
theorem original_product_charts_of_synchronized_row (hu : u < 0) (ho : Tendsto order atTop atTop)
    (K : ℕ → Set M) (htrack : ∀ n, (A n).TracksPhysicalCurvature H hdom (K n))
    (α : RoundLink) (Lk : BufferedCompactLevelLimit H x₀ (fun n => (d n : ℝ)) hd α)
    (hidx : Lk.index = id) :
    Nonempty (OriginalProductCharts S Lk.limitMetric α
      (physicalSequence A htan hT hε hzero).physicalMetricFamily (sliceTime A)
      (fun n => (A n).mark) u) := by
  let R := physicalSequence A htan hT hε hzero
  obtain ⟨W⟩ := original_product_charts_of_buffered_levels A htan hT hε hzero H α hu ho K htrack Lk
  have hG : (fun n r => R.physicalMetricFamily n r) =
      (fun n r => (A n).metricAtSecondTime hdom r) := by
    funext n r
    exact physicalMetric_eq_stage A htan hT hε hzero n r
  have W' : OriginalProductCharts S Lk.limitMetric α (fun n r => R.physicalMetricFamily n r)
      (sliceTime A) (fun n => (A n).mark) u := by
    rw [hG]
    have e (n : ℕ) : Lk.index n = n := congrFun hidx n
    have em : (fun n r => (A (Lk.index n)).metricAtSecondTime hdom r) =
        (fun n r => (A n).metricAtSecondTime hdom r) := by
      funext n; rw [e n]
    have et : (fun n => sliceTime A (Lk.index n)) = sliceTime A := by
      funext n; rw [e n]
    have ex : (fun n => (A (Lk.index n)).mark) = (fun n => (A n).mark) := by
      funext n; rw [e n]
    rw [em,et,ex] at W
    exact W
  exact ⟨W'⟩

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
