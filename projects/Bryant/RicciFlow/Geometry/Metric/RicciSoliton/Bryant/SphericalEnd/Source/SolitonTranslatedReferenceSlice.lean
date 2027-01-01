/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.EuclideanLinkRoundSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedFutureSchedule
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedFutureTests
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedProductSwap

/-! # Recognizing a prescribed slice through the double physical diagonal -/
noncomputable section
open Set Filter Metric MeasureTheory ProbabilityMeasure Topology Manifold Bamler
open Bamler.SmoothFlow Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u v
namespace BryantBlueprint.PhysicalSourceSlabs
open SteadyTranslation
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {E : EntropyFlatTangent S (ofConjugateHeatFlowSupport μ)}
  {B : PhysicalSourceSlabs E.toPhysicalTangentSequence}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "V" => ofConjugateHeatFlowSupport μ
local notation "𝒞" => D.correspondence
local notation "Πst" => B.subsequencePairs D.index
variable {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]

set_option maxHeartbeats 1500000 in
-- The retained physical slices have two independent countable indices.
/-- Original ambient distances, small-ball masses and original curvature radii
on approach from *above* recognize the complete slice at exactly the specified
time, including when every physical correspondence discards that time. -/
theorem RadiusAtlas.round_slice_of_future_original_tests (h : SmoothRiemannianMetric (𝓡 3) N)
    (s : Iio (0 : ℝ)) (hf : (V).flow.IsFutureContinuous) (a : N) (t : ℕ → ℝ)
    (hm : Antitone t) (ht : ∀ k, t k ∈ Ioo (s : ℝ) 0) (hl : Tendsto t atTop (𝓝 (s : ℝ)))
    (κ : ℕ → ℕ → ℕ) (hκ : ∀ k, StrictMono (κ k))
    (hc : ∀ k (o : Option ℕ), t k ∈ (𝒞).times (o.map (κ k)))
    (hJ : ∀ k, ConvergesWithinOnCompacts (fun o => Πst (o.map (κ k)))
      ((𝒞).reindex (Option.map (κ k))) {t k})
    (z : ∀ k n, RiemannianSlice ((euclideanMetric (E := ℝ)).prod h) →
      (Πst (some (κ k n))).flow.Slice ⟨t k, (𝒞).subset_domain _ (hc k (some n))⟩)
    (hD : ∀ R ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ∀ x ∈ closedBall ((RiemannianSlice.homeomorph _) (0,a)) R,
      ∀ y ∈ closedBall ((RiemannianSlice.homeomorph _) (0,a)) R,
        |dist (z k n x) (z k n y) - dist x y| ≤ ε)
    (hM : ∀ R r : ℝ, 0 < r → ∃ m : ℝ≥0∞, 0 < m ∧ ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ∀ x ∈ closedBall ((RiemannianSlice.homeomorph _) (0,a)) R, m ≤
        ((Πst (some (κ k n))).conjugate.probability
          ⟨t k, (𝒞).subset_domain _ (hc k (some n))⟩).toMeasure (ball (z k n x) r))
    {ρ : ℝ≥0∞} (hρ : 0 < ρ) (hr : ∀ᶠ k in atTop, ∀ A : ℝ, ∀ᶠ n in atTop,
      ∀ x : (Πst (some (κ k n))).flow.Slice ⟨t k, (𝒞).subset_domain _ (hc k (some n))⟩,
      dist (z k n ((RiemannianSlice.homeomorph _) (0,a))) x ≤ A →
      ρ ≤ curvatureRadius (B.originalSolution (D.index (κ k n))) x.val (t k)) :
    ∃ θ : (V).flow.Slice ⟨s, mem_Iic.mpr (mem_Iio.mp s.2).le⟩ ≃ RoundCylinder,
      ∀ x y, edist x y = cylinderSliceEDist s (θ x) (θ y) := by
  let G := (euclideanMetric (E := ℝ)).prod h
  let L := RiemannianSlice.homeomorph G
  let o : RiemannianSlice G := L (0,a)
  let : TopologicalSpace.SeparableSpace N :=
    (RiemannianSlice.homeomorph h).symm.surjective.denseRange.separableSpace
      (RiemannianSlice.homeomorph h).symm.continuous
  let : TopologicalSpace.SeparableSpace (RiemannianSlice G) :=
    L.surjective.denseRange.separableSpace L.continuous
  let T (k : ℕ) : (V).times := ⟨t k,(ht k).2.le⟩
  let T₀ : (V).times := ⟨s,mem_Iic.mpr (mem_Iio.mp s.2).le⟩
  have hst (k : ℕ) : T₀ ≤ T k := (ht k).1.le
  have hinner k := D.tendsto_retained_slice_cost (hc k) (show t k ∈ {t k} from rfl) (hJ k)
  obtain ⟨j,hj⟩ := isometric_marking_of_future_tests o _ _
    (fun k n => (Πst (some (κ k n))).conjugate.probability
      ⟨t k,(𝒞).subset_domain _ (hc k (some n))⟩)
    (fun k => (V).conjugate.probability (T k)) ((V).conjugate.probability T₀) hinner
    (D.tendsto_future_slice_cost T₀ (hf T₀) T hst hl) z hD hM
  obtain ⟨m,hpos,hmass⟩ := hM 1 1 one_pos
  have hreg : ∀ x, ρ ≤ D.radius ⟨T₀,x⟩ := by
    apply D.radius_lower_of_future_slices T₀ s.2 (hf T₀) T (fun i j hij => hm hij)
      hst (fun k => (ht k).2) hl
    filter_upwards [hr,hmass] with k hk hmk
    apply D.radius_lower_of_bounded_mass_ball (ht k).2 (hκ k) (hc k)
      (show t k ∈ {t k} from rfl) (hJ k) (fun n => z k n o) hpos 1 _ hk
    exact hmk.mono fun n hn => hn o (mem_closedBall_self zero_le_one)
  apply D.round_slice_of_euclidean_link h s hf (fun x => j (L x.swap))
  · intro x y
    exact (hj.edist_eq _ _).trans ((RiemannianSlice.edist_eq G _ _).trans
      (riemannianEDistOf_prod_swap h (euclideanMetric (E := ℝ)) x y))
  · exact fun _ => hρ.trans_le (hreg _)

end BryantBlueprint.PhysicalSourceSlabs
