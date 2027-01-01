/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedInfinitesimalSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomCoordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.EuclideanConvexSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MeasuredRoundSeed
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration
import RicciFlow.Bamler.MetricFlow.IntrinsicLimit
import RicciFlow.Geometry.Metric.LengthSpace

/-! # Convex Euclidean tangent slices at singular points of the round seed -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint
open SphericalEnd
open PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
  PhysicalSourceSlabs.InteriorTangentSequence.nonzero
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport μ
variable {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

theorem PhysicalSourceSlabs.InteriorTangentSequence.isIntrinsic_stage
    {t : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (E : InteriorTangentSequence B t Q) (i : ℕ) :
    (E.stage i).flow.IsIntrinsic := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  intro v
  let g := (E.zoomSolution i).base.metric v
  let : PseudoMetricSpace S.Space := g.toPseudoMetricSpace
  have hi : Isometry (E.coordinate i v) := fun x y => (E.coordinate_edist i v x y).symm
  let e : (E.stage i).flow.Slice v ≃ᵢ S.Space :=
    ⟨Equiv.ofBijective _ ⟨hi.injective, E.surjective_coordinate i v⟩, hi⟩
  exact e.isLengthSpace_iff.mpr g.isLengthSpace_toPseudoMetricSpace

set_option maxHeartbeats 1500000 in
-- The original correspondence contains two nested restrictions to the support of a kernel.
/-- Intrinsicity is inherited from the complete physical Ricci solutions on the
original diagonal by Bamler II, journal Theorem 8.3. -/
theorem PhysicalSourceSlabs.InteriorTangentSequence.isAlmostAlwaysIntrinsic
    {t : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (E : InteriorTangentSequence B t Q)
    (hQ : Q.flow.IsHConcentrated (bamlerHn 4)) :
    Q.flow.IsAlmostAlwaysIntrinsic := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  apply E.converges.isAlmostAlwaysIntrinsic ordConnected_Iic (H := bamlerHn 4)
  · intro o
    cases o with
    | none => exact hQ
    | some i =>
      have hh : (B.flow (E.index i)).IsHConcentrated (bamlerHn 4) := by
        simpa only [PhysicalSourceSlabs.flow, Euc, finrank_euclideanSpace_fin] using
          isHConcentrated_metricFlowOfRicciFlowOn ordConnected_Ioc
            (B.ricci (E.index i)) (B.rescaled (E.index i))
      exact (hh.restrictSupport (B.measures (E.index i))).rescaledPointedPair
        ⟨t, E.time_mem i⟩ (E.point i) (E.scale i)
  · intro i
    exact (E.isIntrinsic_stage i).isAlmostAlwaysIntrinsic

set_option maxHeartbeats 1500000 in
-- The original correspondence contains two nested restrictions to the support of a kernel.
/-- At each strictly earlier zero of the original radius in the round seed, a
negative-entropy measured infinitesimal tangent has almost every slice isometric
to a closed convex subset of Euclidean four-space. -/
theorem PhysicalSourceSlabs.RadiusAtlas.exists_negative_entropy_euclidean_convex_tangent
    {Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))} (hround : HasRoundThreeCylinderSlices Q₀)
    (e : Q₀.AEIsometry (P)) (D : B.RadiusAtlas p) (b : (P).times) (x : (P).flow.Slice b)
    (hb : (b : ℝ) < 0) (hz : D.radius ⟨b, x⟩ = 0) :
    ∃ Q : MetricFlowPair.{u} (Iic (0 : ℝ)), (P).IsTangentFlowAt b x Q ∧
      Q.flow.IsHConcentrated (bamlerHn 4) ∧
      (∀ v, Q.conjugate.variance v ≤ ENNReal.ofReal ((bamlerHn 4 : ℝ) * -(v : ℝ))) ∧
      (∃ E : InteriorTangentSequence B b Q, E.entropy < 0) ∧
      ∀ᵐ t : ℝ, ∀ (ht : t ∈ Q.times), t < 0 → ∃ j : Q.flow.Slice ⟨t, ht⟩ → Euc 4,
        Isometry j ∧ IsClosed (range j) ∧ Convex ℝ (range j) := by
  obtain ⟨Q, hQ, hc, hv, E, hneg⟩ := D.exists_negative_entropy_tangent b x hb hz
  refine ⟨Q, hQ, hc, hv, ⟨E, hneg⟩, ?_⟩
  have hi := E.isAlmostAlwaysIntrinsic hc
  have hall := measure_eq_zero_iff_ae_notMem.mp hi
  filter_upwards [hall, ae_euclidean_embedding_of_round_seed_tangent
    (ae_round_coordinates_of_seed hround e) b hb x hQ] with t ht hj
  intro htime hf
  obtain ⟨j, hj, hclosed⟩ := hj htime hf
  have hlength : IsLengthSpace (Q.flow.Slice ⟨t, htime⟩) := by
    by_contra hn
    exact ht ⟨⟨t, htime⟩, hn, rfl⟩
  exact ⟨j, hj, hclosed, convex_range_of_isometry_of_length hlength hj⟩
end BryantBlueprint
