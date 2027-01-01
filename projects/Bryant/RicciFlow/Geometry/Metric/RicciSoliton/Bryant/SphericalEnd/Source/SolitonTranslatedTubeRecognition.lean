/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedTubeProbability

/-! # Exact-time round-slice rigidity from original finite tube geometry and one majority -/
noncomputable section
open Set Filter Metric MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlow Bamler.MetricFlowPair DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u v
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {E : EntropyFlatTangent S (ofConjugateHeatFlowSupport μ)}
  {B : PhysicalSourceSlabs E.toPhysicalTangentSequence}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "V" => ofConjugateHeatFlowSupport μ
local notation "𝒞" => D.correspondence
local notation "Πst" => B.subsequencePairs D.index
variable {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]

private theorem dist_pastLabel_to_supported (j : ℕ) (s : physicalWindow j) (hs : (s : ℝ) < 0)
    (x : S.Space) (y : (B.supportedPair j).flow.Slice s) :
    dist (B.physicalPastLabel j s hs x) y = B.originalDist j s x y.val := by
  rw [dist_edist]
  rfl

set_option maxHeartbeats 1600000 in
-- The timewise extraction and physical radius correspondence give independent indices.
include D in
/-- A smooth compact simply connected link, tested solely by finite estimates on the
original compact Ricci flows, gives the entire round metric slice at the prescribed
time. One majority at moving anchor times is the only original probability input. -/
theorem RadiusAtlas.round_slice_of_original_tube (h : SmoothRiemannianMetric (𝓡 3) N)
    (a : N) (s : Iio (0 : ℝ)) (hf : (V).flow.IsFutureContinuous)
    (z : ℕ → RiemannianSlice ((euclideanMetric (E := ℝ)).prod h) → S.Space)
    (U : ℕ → Set S.Space) (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 (s : ℝ)))
    (hU : ∀ᶠ j in atTop, ∃ hv : c j ∈ physicalWindow j,
      1 / 2 ≤ ((B.measures j).probability ⟨c j, hv⟩).toMeasure.real (U j))
    {η : ℝ} (hη : 0 < η)
    (T : B.OriginalTubeTests ((RiemannianSlice.homeomorph _) (0, a)) s η z U) :
    ∃ θ : (V).flow.Slice ⟨s, mem_Iic.mpr (mem_Iio.mp s.2).le⟩ ≃ RoundCylinder,
      ∀ x y, edist x y = cylinderSliceEDist s (θ x) (θ y) := by
  let G := (euclideanMetric (E := ℝ)).prod h
  let o : RiemannianSlice G := (RiemannianSlice.homeomorph G) (0, a)
  obtain ⟨t,hanti,ht,hl,hex⟩ := D.exists_retained_future_schedule s s.2
  choose κ hκ htime hJ using hex
  let j (k n : ℕ) := D.index (κ k n)
  have hinc (k : ℕ) : StrictMono (j k) := D.strictMono.comp (hκ k)
  let tₙ (k n : ℕ) : physicalWindow (j k n) :=
    ⟨t k,(𝒞).subset_domain (some (κ k n)) (htime k (some n))⟩
  let pₙ (k n : ℕ) (x : RiemannianSlice G) :=
    B.physicalPastLabel (j k n) (tₙ k n) (ht k).2 (z (j k n) x)
  obtain ⟨ρ,hρ,hrad⟩ := T.exists_original_radius hη
  have hoff : Tendsto (fun k => |t k-(s : ℝ)|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (hl.sub_const (s : ℝ)).abs
  refine D.round_slice_of_future_original_tests h s hf a t hanti.antitone ht hl κ hκ htime hJ pₙ
    ?_ ?_ (ENNReal.ofReal_pos.mpr hρ) ?_
  · intro R ε hε
    filter_upwards [T.distance t hl R ε hε] with k hk
    filter_upwards [(hinc k).tendsto_atTop.eventually hk] with n hn x hx y hy
    exact (congrArg (fun v : ℝ => |v-dist x y|) (B.physicalPastLabel_dist (j k n) (tₙ k n)
      (ht k).2 (z (j k n) x) (z (j k n) y))).le.trans (hn x hx y hy)
  · intro R r hr
    obtain ⟨δ,hδ,m,hm,hmass⟩ := T.exists_original_ball_mass s.2 hη c hc hU R r hr
    refine ⟨m,hm,?_⟩
    filter_upwards [hoff.eventually_lt_const hδ] with k hk
    filter_upwards [(hinc k).tendsto_atTop.eventually hmass] with n hn x hx
    exact (hn (tₙ k n) hk.le x hx).trans
      (B.physicalPastLabel_ball_mass (j k n) (tₙ k n) (ht k).2 (z (j k n) x) r).symm.le
  · filter_upwards [hoff.eventually_lt_const (half_pos hη)] with k hk
    intro A
    filter_upwards [(hinc k).tendsto_atTop.eventually (hrad A)] with n hn x hx
    exact hn (t k) hk.le x.val ((dist_pastLabel_to_supported (j k n) (tₙ k n)
      (ht k).2 (z (j k n) o) x).ge.trans hx)

end BryantBlueprint.PhysicalSourceSlabs
