/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedKernelMassOnTheMovingSolitonCollar
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelMixtureOnAMetricSlice
import RicciFlow.VolumeDichotomy.ClosedAllPoleKernelDensitiesOnPhysicalMetricCharts
import RicciFlow.VolumeDichotomy.TangentRetainedRegularity

/-! # Terminal probability on the prescribed moving physical collar -/
noncomputable section
open Set MeasureTheory Topology DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
  PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private local instance {Z : Type*} [TopologicalSpace Z] (U : TopologicalSpace.Opens Z) :
    MeasurableSpace U := borel U

private local instance {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y] [IsManifold (𝓡 4) ∞ Y] [T2Space Y]
    [SigmaCompactSpace Y] (U : TopologicalSpace.Opens Y) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)

/-- The same fixed metric model, equipped with its physical age times the unit
metric, is an open locally isometric chart at every negative soliton time. -/
theorem soliton_age_scaled_metric_chart {I : Set ℝ} {F : MetricFlow.{u} I}
    {μ : F.ConjugateHeatFlow} {hI : IsSolitonTimes I} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (A : SolitonModel hI F μ X) (s : I)
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X) (hj : IsOpenEmbedding j)
    (distances : ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (j x) (j y) = riemannianEDistOf M.metric x y) :
    let k := A.phiInv s ∘ j
    IsOpenEmbedding k ∧ ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (k x) (k y) = riemannianEDistOf (scaleMetric (-s) (neg_pos.mpr (hI.neg s.2)) M.metric)
        x y := by
  intro k
  let : NeZero (solitonScale s) := ⟨(solitonScale_pos (hI.neg s.2)).ne'⟩
  have he : IsOpenEmbedding (A.phiInv s) := (A.slice s).symm.toHomeomorph.isOpenEmbedding.comp
    (ScaledMetric.homeomorph (solitonScale s) X).isOpenEmbedding
  refine ⟨he.comp hj,?_⟩
  intro p
  obtain ⟨B,hB,localDistance⟩ := distances p
  refine ⟨B,hB,?_⟩
  intro x hx y hy
  rw [edistOf_scale,← localDistance x hx y hy]
  change edist (A.phiInv s (j x)) (A.phiInv s (j y)) = _
  rw [edist_dist,A.dist_eq,A.phi_phiInv,A.phi_phiInv,edist_dist,
    ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  rw [solitonScale,Real.coe_sqrt,Real.coe_toNNReal (-(s : ℝ)) (neg_nonneg.mpr (hI.neg s.2).le)]

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- On an actual negative-time slice the backward evolution of any terminal
probability has its averaged two-point density relative to the physical age
times the unit metric. -/
theorem original_terminal_mass_in_scaled_soliton_model (dim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (reg : BamlerCurvatureRadiusStatement E N)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X) (hj : IsOpenEmbedding j)
    (distances : ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (j x) (j y) = riemannianEDistOf M.metric x y) :
    let S := P.originalOpenPairs none
    let q (s : S.times) : ↥(Q.times ∩ Iio (0 : ℝ)) := ⟨s,s.2.2,s.2.1⟩
    ∀ (s t : S.times) (prior : s < t) (o : S.flow.Slice s),
      HasCubicCoordinateTubeBound o (range (SliceManifold.toSlice (F := S.flow) (n := 4) s.2))ᶜ →
    ∀ m : ProbabilityMeasure (S.flow.Slice t),
      let k (y : M.M) := A.phiInv (q s) (j y)
      (m.toMeasure.bind (S.flow.kernel s t prior.le)).comap k =
        (riemannianVolumeMeasure (𝓡 4) M.M
          (scaleMetric (-(s : ℝ)) (neg_pos.mpr s.2.1) M.metric)).withDensity (fun y =>
            ENNReal.ofReal (∫ p, S.flow.regularPartHeatKernel ⟨t,p⟩ ⟨s,k y⟩ ∂m.toMeasure)) := by
  intro S q s t prior o tubes m k
  let : BorelSpace M.M := ⟨rfl⟩
  let R : PointedRiemannianManifold (𝓡 4) :=
    { M with metric := scaleMetric (-(s : ℝ)) (neg_pos.mpr s.2.1) M.metric }
  obtain ⟨openMap,localMetric⟩ := soliton_age_scaled_metric_chart A (q s) M j hj distances
  have times := P.originalOpenPairs_times full none
  have ord : S.times.OrdConnected := times.symm ▸ ordConnected_Iio
  have past (a : ℝ) (ha : a ∈ S.times) : ∃ b ∈ S.times, b < a :=
    ⟨a-1,times.ge ((sub_one_lt a).trans (times.le ha)),sub_one_lt a⟩
  let ν := riemannianVolumeMeasure (𝓡 4) M.M R.metric
  let : IsLocallyFiniteMeasure ν := riemannianVolumeMeasure_isLocallyFiniteMeasure R.metric
  have density := original_terminal_probability_density_on_metric_chart S.flow ord past s t prior m
    k openMap.continuous openMap.measurableEmbedding ν (fun p =>
      P.original_ordinary_kernel_density_on_whole_metric_chart dim full terminal conc reg s o tubes
        R k openMap localMetric ⟨t,p⟩ prior)
  exact density.2

set_option maxHeartbeats 1500000 in
-- The two measures are presented on the same open slice through different restriction maps.
/-- On each slice of the moving collar the actual backward law of any later
probability has the original two-point-kernel average as density with respect
to the moving metric. The statement includes all measurable sets. -/
theorem original_terminal_mass_in_moving_soliton_coordinates (dim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (reg : BamlerCurvatureRadiusStatement E N)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X) (hj : IsOpenEmbedding j)
    (distances : ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (j x) (j y) = riemannianEDistOf M.metric x y)
    (f : C^∞⟮𝓡 4, M.M; ℝ⟯) (patch : LocalSoliton.LocalGradientPatch M.metric f M.basepoint) :
    let S := P.originalOpenPairs none
    let q (s : S.times) : ↥(Q.times ∩ Iio (0 : ℝ)) := ⟨s,s.2.2,s.2.1⟩
    ∀ (s t : S.times) (prior : s < t) (_ : (s : ℝ) ∈ Metric.ball (-1 : ℝ) patch.δ)
      (o : S.flow.Slice s), HasCubicCoordinateTubeBound o
        (range (SliceManifold.toSlice (F := S.flow) (n := 4) s.2))ᶜ →
    ∀ m : ProbabilityMeasure (S.flow.Slice t),
      let k (y : M.M) := A.phiInv (q s) (j y)
      (m.toMeasure.bind (S.flow.kernel s t prior.le)).comap
          (fun y : patch.U => k (patch.flow s y)) =
        (riemannianVolumeMeasure (𝓡 4) patch.U (patch.metric s)).withDensity (fun y =>
          ENNReal.ofReal (∫ p, S.flow.regularPartHeatKernel ⟨t,p⟩ ⟨s,k (patch.flow s y)⟩
            ∂m.toMeasure)) := by
  intro S q s t prior ht o tubes m k
  let : BorelSpace M.M := ⟨rfl⟩
  have emb := (soliton_age_scaled_metric_chart A (q s) M j hj distances).1
  let v (y : M.M) := ENNReal.ofReal (∫ p, S.flow.regularPartHeatKernel ⟨t,p⟩ ⟨s,k y⟩ ∂m.toMeasure)
  exact patch.comap_original_slice_density (t := (s : ℝ)) ht
    (m.toMeasure.bind (S.flow.kernel s t prior.le)) (j := k) emb.measurableEmbedding v
    (P.original_terminal_mass_in_scaled_soliton_model dim full terminal conc reg A M j hj distances
      s t prior o tubes m)

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
