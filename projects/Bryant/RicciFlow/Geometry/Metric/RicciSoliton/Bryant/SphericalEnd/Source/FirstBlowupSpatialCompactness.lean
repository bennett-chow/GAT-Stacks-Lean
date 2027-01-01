/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupRadiusAtlas
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupRadiusGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalCurvatureInjectivity

/-! # Smooth spatial compactness of the original closed-manifold balls -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Volume
open RicciFlow.Bamler.Regularity
open Metric DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Integral.Measure RicciFlow.Bamler.Volume
open scoped Topology NNReal ENNReal ContDiff Manifold
universe u
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t p l a b)
private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩

/-- The pointed spatial sequence of original rescalings at a retained physical time. -/
def spatialSequence (ρ : ℕ → ℕ) (s : ℝ) (m : ℕ → S.Space) : PointedRiemannianSeq 𝓘(ℝ, Euc 4) :=
  ⟨fun n => B.pointedMetric (ρ n) s (m n)⟩

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- Uniform original curvature-radius control on each bounded ball produces one
complete connected smooth limit and coherent compact comparison maps on an exhaustion.
The metric convergence uses the canonical source geometry and the limit reference metric. -/
theorem exists_spatial_compact_limit_of_ball_radii
    (ρ : ℕ → ℕ) (s : Ioc a b) (m : ℕ → S.Space)
    (hradii : ∀ A : ℝ, 0 < A → ∃ r > 0, ∀ᶠ n in atTop, ∀ x ∈
      riemannianClosedBallOf (B.metric (ρ n) s) (m n) A,
        ENNReal.ofReal r < curvatureRadius (B.solution (ρ n)) x s) :
    ∃ D : MetricCompactLimit (B.spatialSequence ρ s m),
      (∀ k, D.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData D.maps k) ∧
      (∀ k, let W := D.convergence.metrics.domain k
        let _ : TopologicalSpace (MetricSourceDomain D.maps k) := W.topology
        let _ : ChartedSpace (Euc 4) (MetricSourceDomain D.maps k) := W.charted
        let _ : IsManifold 𝓘(ℝ, Euc 4) ∞ (MetricSourceDomain D.maps k) := W.smooth
        W.referenceMetric = W.limitMetric) ∧ ConnectedSpace D.limit.M := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  let X := B.spatialSequence ρ s m
  have hcomp : SeqMetricComplete X := ⟨fun n => B.pointedMetric_complete _ _ _⟩
  have hconn (n : ℕ) : ConnectedSpace (X.obj n).M := (inferInstance : ConnectedSpace S.Space)
  apply exists_canonical_metric_compact_limit_of_local_curvature_injectivity X hcomp hconn
  · intro A hA j
    obtain ⟨r,hr,hall⟩ := hradii A hA
    obtain ⟨C,hC,hbound⟩ := B.exists_curvatureJet_bound_of_radius s hr j
    exact ⟨C,hC,hall.mono (fun n hn x hx => hbound _ x (hn x hx))⟩
  · intro A hA
    obtain ⟨r,hr,hall⟩ := hradii A hA
    obtain ⟨η,hη,hbound⟩ := B.exists_injectivity_bound_of_radius s hr
    exact ⟨η,hη,hall.mono (fun n hn x hx => hbound _ _ x (hn x hx))⟩

end BryantBlueprint.FirstBlowupSlab
