/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedConvergenceChartSliceDensity
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # Smooth metric and actual density convergence on the same stage maps

A fixed tail of the prescribed correspondence suffices on a single atlas
member at its interior time. The chart may have smaller domain than the
regular slice. Bamler II, revised Theorem 9.21(a),(f).
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (D : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- On every late stage the actual manifold coordinates pull the original
metric back to exactly the metric used by the native convergence chart. -/
private theorem eventually_originalStageSliceMap_metric
    (K : ConvergenceChart D.poleRows D.comparison ∅) (y₀ : K.lim.Carrier)
    {t : ℝ} (ht : t ∈ K.lim.times) (htop : t < h) :
    ∀ᶠ i in atTop, ∃ hd : IsLocalDiffeomorph (𝓡 K.lim.dim) 𝓘(ℝ, E) ∞
        (D.originalStageSliceMap K t htop i),
      Function.Injective (D.originalStageSliceMap K t htop i) ∧
      ∀ hn : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart i).dim) ∞ (K.toCarrier i),
        localPullMetric (D.metric i t) (D.originalStageSliceMap K t htop i) hd =
          localPullMetric ((K.chart i).metric t) (K.toCarrier i) hn := by
  have hdepth := (tendsto_natCast_atTop_atTop.comp D.depth_tendsto :
    Tendsto (fun i => (D.depth i : ℝ)) atTop atTop)
  filter_upwards [K.eventually_embedding, hdepth.eventually (eventually_gt_atTop (-t))]
    with i he hlate
  let τ : (K.chart i).times := ⟨t, he.1 ht⟩
  change -t < (D.depth i : ℝ) at hlate
  have hi : -((D.depth i : ℝ) + 1) < (τ : ℝ) := by
    change -((D.depth i : ℝ) + 1) < t
    linarith
  let f := closedActualSliceCoordinates hh (D.depth i) (D.metric i) (D.ricciFlow i) (D.pole i)
    (K.chart i) τ htop
  have hdim := closedActualSliceChart_dim_eq hh (D.depth i) (D.metric i) (D.ricciFlow i)
    (D.pole i) (K.chart i) τ htop hi (K.toCarrier i y₀)
  have hf : IsLocalDiffeomorph (𝓡 (K.chart i).dim) 𝓘(ℝ, E) ∞ f :=
    isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr
      (closedActualSliceCoordinates_localDiffeomorph _ _ _ _ _ _ _ _ hdim)
  have hmetric : localPullMetric (D.metric i t) f hf = (K.chart i).metric t := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [localPullMetric_inner]
    exact (closedActualSliceCoordinates_smooth_metric hh (D.depth i) (D.metric i)
      (D.ricciFlow i) (D.pole i) (K.chart i) τ htop hdim).2 y v w
  have hmap : D.originalStageSliceMap K t htop i = f ∘ K.toCarrier i := by
    funext x
    simp only [originalStageSliceMap, dite_eq_left (he.1 ht)]
    rfl
  rw [hmap]
  have comp := isLocalDiffeomorph_comp hf he.2.2
  refine ⟨comp, (closedActualSliceCoordinates_openEmbedding hh (D.depth i) (D.metric i)
    (D.ricciFlow i) (D.pole i) (K.chart i) τ htop hi).injective.comp he.2.1, ?_⟩
  intro hn
  rw [← localPullMetric_comp _ _ _ hf hn comp, hmetric]

/-- A single strict subsequence supplies every metric derivative order on
every compact subset of this time slice, with the original manifold map. -/
theorem originalStageSliceMap_smooth_metric_on_tail
    (K : ConvergenceChart D.poleRows D.comparison ∅) (y₀ : K.lim.Carrier)
    {t : ℝ} (ht : t ∈ K.lim.times) (htop : t < h) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ hd : ∀ i, IsLocalDiffeomorph (𝓡 K.lim.dim) 𝓘(ℝ, E) ∞
        (D.originalStageSliceMap K t htop (σ i)),
        (∀ i, Function.Injective (D.originalStageSliceMap K t htop (σ i))) ∧
        MetricCInfConvergenceOnCompacts (fun i => localPullMetric (D.metric (σ i) t)
          (D.originalStageSliceMap K t htop (σ i)) (hd i)) (K.lim.metric t) (K.lim.metric t) := by
  obtain ⟨j, hj⟩ := eventually_atTop.mp (D.eventually_originalStageSliceMap_metric K y₀ ht htop)
  let σ (i : ℕ) := i + j
  have hσ : StrictMono σ := fun _ _ hij => Nat.add_lt_add_right hij j
  choose hd hInj hMetric using fun i => hj (σ i) (Nat.le_add_left j i)
  refine ⟨σ, hσ, hd, hInj, ?_⟩
  intro A hA m ε hε
  apply eventually_atTop.mp
  have he := K.metric_tendsto A hA t t (by simpa using ht) m ε hε
  filter_upwards [hσ.tendsto_atTop.eventually he] with i hi
  obtain ⟨hn, hsmall⟩ := hi
  rw [hMetric i hn]
  exact hsmall t ⟨le_rfl, le_rfl⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
