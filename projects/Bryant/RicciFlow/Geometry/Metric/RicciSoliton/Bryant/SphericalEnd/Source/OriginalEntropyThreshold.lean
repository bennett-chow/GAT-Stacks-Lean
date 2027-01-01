/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalRadiusAtlas
import RicciFlow.Bamler.Regularity.CanonicalEntropyRegularity

/-! # A recentered entropy threshold on the original compact approximations
Bamler’s entropy regularity theorem bounds the physical curvature radius from below.
The marked convergence of the original radii then places the limit point in an actual chart. -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)

theorem RadiusAtlas.mem_chart_of_positive_radius (z : (ofConjugateHeatFlowSupport μ).flow.SpaceTime)
    (ht : (z.time : ℝ) < 0) (hz : 0 < D.radius z) :
    ∃ j, z ∈ range (D.chart j).lim.toSpaceTime := by
  apply (mem_iUnion (s := fun j => range (D.chart j).lim.toSpaceTime)).mp
  rw [D.image.2]
  exact ⟨Classical.not_not.mp (fun hn => hz.ne' ((D.zero_iff z ht).2 hn)), ht⟩

/-- Uniform recentered entropy regularity for original compact source poles with
arbitrary moving times converging to a finite real time. -/
theorem exists_original_nash_curvature_threshold (B : PhysicalSourceSlabs R) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ (κ : ℕ → ℕ), StrictMono κ →
      ∀ (t : ∀ i, physicalWindow (κ i)) (x : ℕ → S.Space) (s : ℝ),
        Tendsto (fun i => (t i : ℝ)) atTop (𝓝 s) → ∀ r : ℝ, 0 < r →
        (∀ᶠ i in atTop, -ε ≤ pointedNashEntropy (B.originalSolution (κ i)).base.metric
          (B.normalizedKernel (κ i)) ((t i : ℝ) - r ^ 2) (t i) (x i)) →
        ∀ᶠ i in atTop, ENNReal.ofReal (ε * r) ≤ curvatureRadius (B.originalSolution (κ i))
          (x i) (t i) := by
  obtain ⟨ε, hε, he1, hreg⟩ := exists_canonical_entropy_regularity_scale.{u} 4 (by decide)
  refine ⟨ε, hε, he1, ?_⟩
  intro κ hκ t x s ht r hr hn
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  let a := s - r ^ 2 - 1
  have htime : ∀ᶠ i in atTop, a < (t i : ℝ) - r ^ 2 :=
    (ht.sub_const (r ^ 2)).eventually (lt_mem_nhds (sub_lt_self _ zero_lt_one))
  have hwin := hκ.tendsto_atTop.eventually
    (eventually_subset_physicalWindow a 0 (fun _ h => h.2))
  filter_upwards [hn, htime, hwin] with i hN hlt hw
  apply hreg S.Space _ (B.originalSolution (κ i)) ordConnected_Ioc
    (interior_subset_regular _) (B.ricci _) _ (B.rescaled _) (x i) (t i) r hr _ hN
  exact fun s hs => hw ⟨hlt.le.trans hs.1, hs.2.trans (t i).2.2⟩

/-- A single dimensional entropy threshold controls every recentered sequence of original
poles. Only the limiting comparison is assumed at the chosen positive scale.
The growing physical time domains eventually contain the necessary comparison interval. -/
theorem RadiusAtlas.exists_recentered_nash_regularity :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    let Cρ := reindexOriginalSources (ofConjugateHeatFlowSupport μ) B.flow B.measures D.index
      B.originalCorrespondenceOnSupports
    ∀ z : (ofConjugateHeatFlowSupport μ).flow.SpaceTime, (z.time : ℝ) < 0 →
      ∀ (t : ∀ i, physicalWindow (D.index i)) (x : ℕ → S.Space),
        Cρ.PointConvergesWithin (fun o => match o with | none => z.time | some k => t k)
          (fun o => match o with | none => z.point | some k => x k) ∅ →
        ∀ r : ℝ, 0 < r →
          (∀ᶠ i in atTop, -ε ≤ pointedNashEntropy (B.originalSolution (D.index i)).base.metric
            (B.normalizedKernel (D.index i)) ((t i : ℝ) - r ^ 2) (t i) (x i)) →
          ENNReal.ofReal (ε * r) ≤ D.radius z ∧
            ∃ j, z ∈ range (D.chart j).lim.toSpaceTime := by
  obtain ⟨ε, hε, he1, hreg⟩ := exists_original_nash_curvature_threshold B
  refine ⟨ε, hε, he1, ?_⟩
  dsimp only
  intro z hz t x hx r hr hn
  have hrad := le_of_tendsto_of_tendsto tendsto_const_nhds (D.original_point_limits z hz t x hx)
    (hreg D.index D.strictMono t x _ hx.1 r hr hn)
  exact ⟨hrad, D.mem_chart_of_positive_radius z hz
    ((ENNReal.ofReal_pos.mpr (mul_pos hε hr)).trans_le hrad)⟩

/-- The same regularity conclusion in the supported correspondence of the chart atlas.
This form can take its marked approximating points directly from heat-kernel convergence. -/
theorem RadiusAtlas.exists_supported_nash_regularity :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ z : (ofConjugateHeatFlowSupport μ).flow.SpaceTime, (z.time : ℝ) < 0 →
      ∀ xs : ∀ k, (B.subsequencePairs D.index (some k)).flow.SpaceTime,
        D.correspondence.PointConvergesWithin (fun o => (extend z xs o).time)
          (fun o => (extend z xs o).point) ∅ →
        ∀ r : ℝ, 0 < r →
          (∀ᶠ i in atTop, -ε ≤ pointedNashEntropy (B.originalSolution (D.index i)).base.metric
            (B.normalizedKernel (D.index i)) (((xs i).time : ℝ) - r ^ 2) (xs i).time
              (xs i).point.val) →
          ENNReal.ofReal (ε * r) ≤ D.radius z ∧
            ∃ j, z ∈ range (D.chart j).lim.toSpaceTime := by
  obtain ⟨ε, hε, he1, hreg⟩ := exists_original_nash_curvature_threshold B
  refine ⟨ε, hε, he1, ?_⟩
  intro z hz xs hx r hr hn
  have hrad := le_of_tendsto_of_tendsto tendsto_const_nhds (D.supported_point_limits z hz xs hx)
    (hreg D.index D.strictMono (fun i => (xs i).time) (fun i => (xs i).point.val)
      _ hx.1 r hr hn)
  exact ⟨hrad, D.mem_chart_of_positive_radius z hz
    ((ENNReal.ofReal_pos.mpr (mul_pos hε hr)).trans_le hrad)⟩

end BryantBlueprint.PhysicalSourceSlabs
