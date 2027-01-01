/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RankOneCurvatureJets
import RicciFlow.VolumeDichotomy.SectionalEvolutionNativeFrames
import RicciFlow.VolumeDichotomy.CenteredFlowChartCurvature
import RicciFlow.VolumeDichotomy.IntrinsicRankOneDerivatives
import RicciFlow.VolumeDichotomy.TerminalSliceJetClosure
import RicciFlow.VolumeDichotomy.Proposition22RankOne

/-! # Basepoint curvature jets in an independently supplied smooth limit

The chart is universally quantified. Its genuine smooth metric convergence
supplies all curvature-norm comparisons; no center-jet convergence is an input.
The conclusion concerns the basepoint, not a neighborhood isometry.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold DifferentialGeometry
open MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

section MetricConvergence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- All-order genuine curvature norm convergence at a fixed point follows
from smooth metric convergence on compact subsets. -/
theorem curvatureDerivativeNorm_tendsto_of_metricCInf
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ gRef : SmoothRiemannianMetric I M)
    (hc : MetricCInfConvergenceOnCompacts g g₀ gRef) (x : M) (j : ℕ) :
    Tendsto (fun n => curvDerivNorm j (g n) x) atTop (𝓝 (curvDerivNorm j g₀ x)) := by
  have hx := mem_extChartAt_source (I := I) x
  have hxt := (extChartAt I x).map_source hx
  have ht := curvatureDerivativeNorm_tendsto_of_smooth_metric_charts g g₀ x
    (isOpen_extChartAt_target x) Subset.rfl
    (fun i k => chartGram_mapCInf_of_metricConvergence g g₀ gRef hc x i k)
    isCompact_singleton (singleton_subset_iff.mpr hxt)
    (fun _ => extChartAt I x x) (fun _ => mem_singleton _) (mem_singleton _)
    tendsto_const_nhds j
  simpa only [(extChartAt I x).left_inv hx] using ht
end MetricConvergence

universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Every actual curvature derivative norm converges in any supplied centered
smooth flow chart. This is a consequence of the chart's metric convergence. -/
theorem CenteredSmoothFlowChart.curvature_norm_tendsto
    {G : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {x : ℕ → M}
    {a b r R : ℝ} {hab : a ≤ b} (c : CenteredSmoothFlowChart G x a b hab r R)
    {s : ℝ} (hs : s ∈ Icc a b) (y : c.domain.M) (j : ℕ) :
    Tendsto (fun n => curvDerivNorm j (G (c.seq n) s) (c.chartMap n y)) atTop
      (𝓝 (curvDerivNorm j (c.flow.base.metric s) y)) := by
  have hc := curvatureDerivativeNorm_tendsto_of_metricCInf _ _ c.domain.metric
    (c.metricConvergence hs) y j
  simpa only [curvDerivNorm_localPullMetric] using hc

variable [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- Any independently supplied centered smooth limit has scalar and curvature
norm one and vanishing positive-order covariant curvature tensors at its
basepoint, once the full source sequence has the intrinsic rank-one limits.
The conclusion does not assert local symmetry on a neighborhood. -/
theorem IntrinsicRankOneDerivativeDecay.independent_centered_limit_jets
    (hn : normalizedGradientRicciSoliton g f)
    (p : ℕ → ScalarSectionalFrame g f) (hdecay : IntrinsicRankOneDerivativeDecay p)
    (hRm : Tendsto (fun n => curvDerivNorm 0 (scaleMetric _ (p n).scalar_pos g)
      (p n).center) atTop (𝓝 1))
    {a b r R : ℝ} {hab : a ≤ b}
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (p n).scalar_pos)
      (fun n => (p n).center) a b hab r R) (h₀ : 0 ∈ Icc a b) :
    metricScalarAt (c.flow.base.metric 0) c.domain.basepoint = 1 ∧
    curvDerivNorm 0 (c.flow.base.metric 0) c.domain.basepoint = 1 ∧
    ∀ j : ℕ, curvCovDeriv (c.flow.base.metric 0) (j+1) c.domain.basepoint = 0 := by
  have hnorm (j : ℕ) : curvDerivNorm j (c.flow.base.metric 0) c.domain.basepoint =
      if j = 0 then 1 else 0 := by
    have hc := c.curvature_norm_tendsto h₀ c.domain.basepoint j
    simp only [c.center_eq,scalarBlowupMetric,zero_div,scalarCanonicalMetric,
      canonicalMetricFamily_zero] at hc
    apply tendsto_nhds_unique hc
    by_cases hj : j = 0
    · subst j
      simpa only [Function.comp_def, ite_true] using hRm.comp c.seq_strict.tendsto_atTop
    · have hsource := (hdecay.1 j (by omega)).comp c.seq_strict.tendsto_atTop
      simpa only [Function.comp_def, curvatureDerivativeNorm_scale_rpow, hj, ite_false]
        using hsource
  refine ⟨c.scalar_basepoint_eq_one hn (fun n => (p n).scalar_pos) h₀,?_,?_⟩
  · simpa only [ite_true] using hnorm 0
  · intro j
    apply curvCovDeriv_apply_eq_zero_of_curvDerivNorm_eq_zero
    simpa only [Nat.succ_ne_zero, ite_false] using hnorm (j+1)


universe w
variable {N : Type w} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)] {o : M}
  {hn : normalizedGradientRicciSoliton g f}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The published-input rank-one theorem determines the genuine curvature
jets at the basepoint of every independently supplied centered smooth limit
chart of the given sequence. No selected-limit identification or comparison of
center curvature jets is an input. -/
theorem rank_one_independent_centered_limit_jets_of_zero_avr
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcodim : ClosedFourDimensionalSingularDimension E N)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
    (hcharts : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedLimitRegularSliceExistenceStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hCN : CarrilloNiFourDimensionalStatement.{w})
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    (hCV : CohnVossenSurfaceStatement.{w})
    (v : ℕ → ScalarSectionalFrame g f) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Tendsto (fun n => (v n).matrix) atTop (𝓝 A)) (hrank : A.rank = 1)
    (hf : Tendsto (fun n => f (v n).center) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0))
    {a b r R : ℝ} {hab : a ≤ b}
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (v n).scalar_pos)
      (fun n => (v n).center) a b hab r R) (h₀ : 0 ∈ Icc a b) :
    metricScalarAt (c.flow.base.metric 0) c.domain.basepoint = 1 ∧
    curvDerivNorm 0 (c.flow.base.metric 0) c.domain.basepoint = 1 ∧
    ∀ j : ℕ, curvCovDeriv (c.flow.base.metric 0) (j+1) c.domain.basepoint = 0 := by
  have h := rank_one_derivatives_of_zero_avr W hdim hzero κ hcompare hreg hexclude hvol
    hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV v hA hrank hf hq
  exact IntrinsicRankOneDerivativeDecay.independent_centered_limit_jets hn v h.2.2 h.2.1 c h₀

end RicciFlow.VolumeDichotomy
