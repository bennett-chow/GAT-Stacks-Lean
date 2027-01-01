/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSpatialCompactness
import RicciFlow.Geometry.Metric.PointedCompactIdentification
import RicciFlow.Topology.MetricSpace.PointwiseDistanceSubsequence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Distance
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Subsequence
import RicciFlow.Bamler.Spacetime.MyersSteenrodLocal
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.ForwardDistance

/-! # Sequential alignment of the first spatial smooth maps with their measured marking -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Volume
open RicciFlow.Bamler.Regularity
open Metric RicciFlow.Geometry DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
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


attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
local notation "I₄" => 𝓘(ℝ, Euc 4)

/-- The pointed smooth maps and the measured slice marking approximate the
same limit on a single ordinary subsequence, including at varying points of
a compact set and after all further subsequences. -/
theorem exists_subseq_spatial_map_alignment
    (ρ : ℕ → ℕ) (s : ℝ) (m : ℕ → S.Space) (D : MetricCompactLimit (B.spatialSequence ρ s m))
    (href : ∀ k, (D.convergence.metrics.domain k).referenceMetric =
      (D.convergence.metrics.domain k).limitMetric) (hconn : ConnectedSpace D.limit.M)
    {Z : Type*} [MetricSpace Z] (j : ℕ → S.Space → Z) (F : D.limit.M → Z)
    (hj : ∀ n x y, edist (j n x) (j n y) = riemannianEDistOf (B.metric (ρ n) s) x y)
    (hF : ∀ x, Tendsto (fun k => j (D.subseq k) (D.maps.map k x))
      (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) (𝓝 (F x))) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ κ : ℕ → ℕ, StrictMono κ →
      ∀ (x : D.limit.M) (xs : ℕ → D.limit.M), Tendsto xs atTop (𝓝 x) →
        Tendsto (fun k => j (D.subseq (θ (κ k))) (D.maps.map (θ (κ k)) (xs k)))
          atTop (𝓝 (F x)) := by
  let : TopologicalSpace.MetrizableSpace D.limit.M := Manifold.metrizableSpace I₄ D.limit.M
  let : T3Space D.limit.M := inferInstance
  let : PseudoMetricSpace D.limit.M := D.limit.metric.toPseudoMetricSpace
  let : MetricSpace D.limit.M := MetricSpace.ofT0PseudoMetricSpace D.limit.M
  let : SecondCountableTopology D.limit.M :=
    ChartedSpace.secondCountable_of_sigmaCompact (Euc 4) D.limit.M
  let f (n : ℕ) (y : D.limit.M) := j (D.subseq n) (D.maps.map n y)
  have hd (x y : D.limit.M) : Tendsto (fun k => dist (f k x) (f k y)) atTop (𝓝 (dist x y)) := by
    apply (tendsto_pointed_map_distance D.convergence.metrics href D.limit_complete x y).congr
    intro k
    exact ((dist_edist _ _).trans (congrArg ENNReal.toReal (hj _ _ _))).symm
  obtain ⟨θ, hθ, hθF⟩ := Metric.exists_subseq_pointwise_of_distance_limit hd hF
  refine ⟨θ, hθ, fun κ hκ x xs hxs => ((hθF x).comp hκ.tendsto_atTop).congr_dist ?_⟩
  let σ := θ ∘ κ
  let hσ := hθ.comp hκ
  let Φ := D.maps.compSubseq σ hσ
  let C := D.convergence.metrics.compSubseq σ hσ
  have hdist := Φ.tendsto_edist_map_zero (fun K hK A hA => ?_) hxs
  · have he := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hdist
    rw [ENNReal.toReal_zero] at he
    apply he.congr
    intro n
    exact ((dist_edist _ _).trans (congrArg ENNReal.toReal (hj _ _ _))).symm
  · obtain ⟨N, hN⟩ := exists_pointed_full_ambient_quadratic_control C
      (fun k => href (σ k)) K hK (A ^ 2 - 1) (by nlinarith)
    filter_upwards [eventually_ge_atTop N] with n hn
    intro y hy v
    have hu := (abs_le.mp ((hN n hn).2 y hy v)).2
    exact (sub_le_iff_le_add.mp hu).trans_eq (by ring)

end BryantBlueprint.FirstBlowupSlab
