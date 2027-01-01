/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentGoodSourceSlices
import RicciFlow.VolumeDichotomy.TangentGoodSliceCharts

/-! Actual regular-chart geometry on the unscaled full source slices of
interior tangent rescalings. Ricci sign, chart maps and their metric law all
come from the native regular charts, with no source geometry postulated. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (hfull : Q.times = Iic h) (hb : b < h)
  (z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩)
  (c : ℝ≥0) [NeZero c]
  (s : ((closedLimitInteriorPast Q hfull hb).rescaledPointedPair ⟨0, by simp⟩ z c).times)
  (hdim : ∀ x : (closedLimitStrictPast Q hfull).Slice
      (interiorRescaledPhysicalTime Q hfull hb z c s),
    (closedLimitStrictPast Q hfull).HasLocalDimension
      ⟨interiorRescaledPhysicalTime Q hfull hb z c s, x⟩ 4)
  (hint : (closedLimitStrictPast Q hfull).IsIntrinsicAt
    (interiorRescaledPhysicalTime Q hfull hb z c s))

/-- The true original pole time of the rebased zero slice. -/
def interiorPoleTime : Iio h := ⟨b+0,by change b+0 < h; simpa using hb⟩

/-- The actual normalized probability ball is an original full-slice kernel
ball, with radius divided by the native length scale. -/
theorem interiorScaledSourceRealization_ball_mass_original
    (x : (interiorOriginalSourceRealization Q hfull hb z c s hdim hint).model.M)
    (radius : ℝ) :
    ((((closedLimitInteriorPast Q hfull hb).rescaledPointedPair
      ⟨0, by simp⟩ z c).conjugate.probability s : Measure
        (((closedLimitInteriorPast Q hfull hb).rescaledPointedPair
          ⟨0, by simp⟩ z c).flow.Slice s))).real
      (Metric.ball ((interiorScaledSourceRealization Q hfull hb z c s hdim hint).identify x)
        radius) =
    ((closedLimitStrictPast Q hfull).kernel (interiorRescaledPhysicalTime Q hfull hb z c s)
      (interiorPoleTime hb) (show interiorRescaledPhysicalTime Q hfull hb z c s ≤
        interiorPoleTime hb from by
          change b+(rescaledPointedOldTime (closedLimitInteriorPast Q hfull hb)
            ⟨0, by simp⟩ z c s : ℝ) ≤ b+0
          have hu : (rescaledPointedOldTime (closedLimitInteriorPast Q hfull hb)
              ⟨0, by simp⟩ z c s : ℝ) < 0 :=
            (rescaledPointedOldTime (closedLimitInteriorPast Q hfull hb)
              ⟨0, by simp⟩ z c s).property.2
          linarith) z).real
      (Metric.ball ((interiorOriginalSourceRealization Q hfull hb z c s hdim hint).identify x)
        (radius/(c : ℝ))) := by
  exact rescaledPointedPair_ball_mass (closedLimitInteriorPast Q hfull hb)
    ⟨0, by simp⟩ z c s
    ((interiorScaledSourceRealization Q hfull hb z c s hdim hint).identify x) radius

/-- Original full source metrics inherit the actual regular-chart Ricci sign. -/
theorem interiorOriginalSourceRealization_ricci_nonneg
    (hRic : ∀ φ : (closedLimitStrictPast Q hfull).RegularChart,
      (interiorRescaledPhysicalTime Q hfull hb z c s : ℝ) ∈ φ.openTimes →
      ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x,
        0 ≤ ricciTensor (φ.metric (interiorRescaledPhysicalTime Q hfull hb z c s)) x v v) :
    ∀ x, ∀ v : TangentSpace (𝓡 4) x,
      0 ≤ ricciTensor
        (interiorOriginalSourceRealization Q hfull hb z c s hdim hint).model.metric x v v := by
  change ∀ x, ∀ v : TangentSpace (𝓡 4) x,
    0 ≤ ricciTensor (SliceManifold.metric (closedLimitStrictPast Q hfull)
      (interiorRescaledPhysicalTime Q hfull hb z c s) 4) x v v
  exact sliceMetric_ricci_nonneg_of_regular_charts (closedLimitStrictPast Q hfull)
    ordConnected_Iio
    ⟨h-2,by change h-2 < h; linarith,h-1,by change h-1 < h; linarith,by norm_num⟩
    _ 4 hRic

/-- The actual regular chart inside the original global source model. -/
def interiorOriginalSourceChartMap
    (φ : (closedLimitStrictPast Q hfull).RegularChart)
    (ht : (interiorRescaledPhysicalTime Q hfull hb z c s : ℝ) ∈ φ.openTimes)
    (hn : φ.dim = 4) :
    φ.Carrier → (interiorOriginalSourceRealization Q hfull hb z c s hdim hint).model.M :=
  φ.toSliceManifold ht hn

/-- The chart map is a genuine smooth local diffeomorphism. -/
theorem interiorOriginalSourceChartMap_localDiffeomorph
    (φ : (closedLimitStrictPast Q hfull).RegularChart)
    (ht : (interiorRescaledPhysicalTime Q hfull hb z c s : ℝ) ∈ φ.openTimes)
    (hn : φ.dim = 4) :
    IsLocalDiffeomorph (𝓡 φ.dim) (𝓡 4) ∞
      (interiorOriginalSourceChartMap Q hfull hb z c s hdim hint φ ht hn) :=
  φ.isLocalDiffeomorph_toSliceManifold ht hn

/-- These are the same actual points of the original metric-flow slice. -/
theorem interiorOriginalSourceChartMap_identify
    (φ : (closedLimitStrictPast Q hfull).RegularChart)
    (ht : (interiorRescaledPhysicalTime Q hfull hb z c s : ℝ) ∈ φ.openTimes)
    (hn : φ.dim = 4) (x : φ.Carrier) :
    (interiorOriginalSourceRealization Q hfull hb z c s hdim hint).identify
      (interiorOriginalSourceChartMap Q hfull hb z c s hdim hint φ ht hn x) =
      φ.slice ⟨interiorRescaledPhysicalTime Q hfull hb z c s,ht.1⟩ x := rfl

/-- The actual regular-chart embedding is injective. -/
theorem interiorOriginalSourceChartMap_injective
    (φ : (closedLimitStrictPast Q hfull).RegularChart)
    (ht : (interiorRescaledPhysicalTime Q hfull hb z c s : ℝ) ∈ φ.openTimes)
    (hn : φ.dim = 4) :
    Function.Injective
      (interiorOriginalSourceChartMap Q hfull hb z c s hdim hint φ ht hn) :=
  φ.injective_toSliceManifold ht hn

/-- The pullback of the actual full-source metric is the chart metric. -/
theorem interiorOriginalSourceChartMap_inner
    (φ : (closedLimitStrictPast Q hfull).RegularChart)
    (ht : (interiorRescaledPhysicalTime Q hfull hb z c s : ℝ) ∈ φ.openTimes)
    (hn : φ.dim = 4) (x : φ.Carrier) (v w : TangentSpace (𝓡 φ.dim) x) :
    (interiorOriginalSourceRealization Q hfull hb z c s hdim hint).model.metric.inner
      (interiorOriginalSourceChartMap Q hfull hb z c s hdim hint φ ht hn x)
      (mfderiv (𝓡 φ.dim) (𝓡 4)
        (interiorOriginalSourceChartMap Q hfull hb z c s hdim hint φ ht hn) x v)
      (mfderiv (𝓡 φ.dim) (𝓡 4)
        (interiorOriginalSourceChartMap Q hfull hb z c s hdim hint φ ht hn) x w) =
      (φ.metric (interiorRescaledPhysicalTime Q hfull hb z c s)).inner x v w :=
  φ.inner_sliceMetric_toSliceManifold ht hn x v w

end RicciFlow.VolumeDichotomy
