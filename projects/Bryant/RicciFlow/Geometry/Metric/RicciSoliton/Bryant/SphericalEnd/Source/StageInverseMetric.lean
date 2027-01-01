/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StageSteadyBallCapture
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedInverseComparison

/-! # Two-sided inverse metric control on the steady marked ball -/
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


/-- The inverse of the original comparison controls every vector based anywhere in
a fixed inner physical steady ball, including at its boundary. -/
theorem inverse_metric_at_clock (R : ℝ) (hR : 0 ≤ R) (hT : 2 * (R + 1) ≤ A.radius + T)
    (hε : ε ≤ 1 / 2) [T2Space M] :
    let G := A.metricAtSecondTime hdom (A.markedClock hdom)
    let m := scaleMetric ((d : ℝ)^2) (sq_pos_of_pos hd) g
    ∀ y ∈ riemannianClosedBallOf m x R, y ∈ A.comparison.target ∧
      ∀ v : TangentSpace I₄ y,
        let W := mfderiv I₄ I₄ (A.comparison.symm : M → S.Space) y v
        (1-ε)*G.inner (A.comparison.symm y) W W ≤ m.inner y v v ∧
          m.inner y v v ≤ (1+ε)*G.inner (A.comparison.symm y) W W := by
  rw [A.metricAtSecondTime_clock]
  intro G m
  obtain ⟨hsrc,⟨H⟩⟩ := A.control
  have hR' : 0 < A.radius+T := by linarith
  have hcmp := SteadyTranslation.inverse_comparison_on_ball G m A.comparison A.mark hR' hε
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf G A.mark _).isCompact
    hsrc H
  intro y hy
  have hin : y ∈ riemannianBallOf m (A.comparison A.mark) ((A.radius+T)/2) := by
    change riemannianEDistOf m _ y < _
    rw [A.comparison_mark]
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR).mpr (by linarith))
  obtain ⟨ht,_,hall⟩ := hcmp y hin
  exact ⟨ht,hall⟩

end Single
end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
