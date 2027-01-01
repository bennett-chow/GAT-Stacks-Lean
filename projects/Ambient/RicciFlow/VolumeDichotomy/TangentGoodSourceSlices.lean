/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentInteriorSupport
import RicciFlow.VolumeDichotomy.TangentGoodSliceRicci
import RicciFlow.VolumeDichotomy.TangentRescaledSlice
import RicciFlow.VolumeDichotomy.TangentKernelBallScaling

/-! Actual complete good-source slice metrics for the genuine tangent
rescalings of an interior pole. The source manifold is the canonical global
slice manifold; no smooth source realization, frame, or jet is assumed. -/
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

/-- The actual physical source time, retaining its membership in the
original strict-past domain. -/
def interiorRescaledPhysicalTime {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (hfull : Q.times = Iic h) (hb : b < h)
    (z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩)
    (c : ℝ≥0) [NeZero c]
    (s : ((closedLimitInteriorPast Q hfull hb).rescaledPointedPair ⟨0, by simp⟩ z c).times) :
    Iio h := by
  let u := rescaledPointedOldTime (closedLimitInteriorPast Q hfull hb) ⟨0, by simp⟩ z c s
  refine ⟨b+u,?_⟩
  have hu : (u : ℝ) < 0 := u.property.2
  change b+(u : ℝ) < h
  linarith

/-- Exact physical clock for each actual normalized source slice. -/
@[simp] theorem interiorRescaledPhysicalTime_coe {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (hfull : Q.times = Iic h) (hb : b < h)
    (z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩)
    (c : ℝ≥0) [NeZero c]
    (s : ((closedLimitInteriorPast Q hfull hb).rescaledPointedPair ⟨0, by simp⟩ z c).times) :
    (interiorRescaledPhysicalTime Q hfull hb z c s : ℝ) = b+(s : ℝ)/(c : ℝ)^2 := by
  change b+((s : ℝ)-(-((c : ℝ)^2*0)))/(c : ℝ)^2 = _
  simp only [mul_zero,neg_zero,sub_zero]

/-- The original full good slice underlying an actual normalized source.
Its basepoint is selected from an existing native kernel probability. -/
def interiorOriginalSourceRealization {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (hfull : Q.times = Iic h) (hb : b < h)
    (z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩)
    (c : ℝ≥0) [NeZero c]
    (s : ((closedLimitInteriorPast Q hfull hb).rescaledPointedPair ⟨0, by simp⟩ z c).times)
    (hdim : ∀ x : (closedLimitStrictPast Q hfull).Slice
        (interiorRescaledPhysicalTime Q hfull hb z c s),
      (closedLimitStrictPast Q hfull).HasLocalDimension
        ⟨interiorRescaledPhysicalTime Q hfull hb z c s, x⟩ 4)
    (hint : (closedLimitStrictPast Q hfull).IsIntrinsicAt
      (interiorRescaledPhysicalTime Q hfull hb z c s)) :
    RiemannianSliceRealization (I := 𝓡 4)
      ((closedLimitInteriorPast Q hfull hb).Slice
        ⟨rescaledPointedOldTime (closedLimitInteriorPast Q hfull hb) ⟨0, by simp⟩ z c s,
          (rescaledPointedOldTime (closedLimitInteriorPast Q hfull hb)
            ⟨0, by simp⟩ z c s).property.1⟩) := by
  let F := closedLimitStrictPast Q hfull
  let G := closedLimitInteriorPast Q hfull hb
  let u := rescaledPointedOldTime G ⟨0, by simp⟩ z c s
  let τ := interiorRescaledPhysicalTime Q hfull hb z c s
  let μ := G.kernelProbability ⟨u,u.property.1⟩ ⟨0, by simp⟩ u.property.2.le z
  let q : F.Slice τ := Classical.choice μ.nonempty
  exact goodSliceRealization F ordConnected_Iio
    (by exact ⟨h-2,by change h-2 < h; linarith,h-1,by change h-1 < h; linarith,by norm_num⟩)
    τ.property 4 q hdim hint

/-- The exact normalized native source slice, with actual metric c²g on the
same global good-slice manifold. Full intrinsic support was derived above. -/
def interiorScaledSourceRealization {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (hfull : Q.times = Iic h) (hb : b < h)
    (z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩)
    (c : ℝ≥0) [NeZero c]
    (s : ((closedLimitInteriorPast Q hfull hb).rescaledPointedPair ⟨0, by simp⟩ z c).times)
    (hdim : ∀ x : (closedLimitStrictPast Q hfull).Slice
        (interiorRescaledPhysicalTime Q hfull hb z c s),
      (closedLimitStrictPast Q hfull).HasLocalDimension
        ⟨interiorRescaledPhysicalTime Q hfull hb z c s, x⟩ 4)
    (hint : (closedLimitStrictPast Q hfull).IsIntrinsicAt
      (interiorRescaledPhysicalTime Q hfull hb z c s)) :
    RiemannianSliceRealization (I := 𝓡 4)
      (((closedLimitInteriorPast Q hfull hb).rescaledPointedPair ⟨0, by simp⟩ z c).flow.Slice s) :=
  rescaledPointedSliceRealization (closedLimitInteriorPast Q hfull hb) ⟨0, by simp⟩ z c s
    (interiorOriginalSourceRealization Q hfull hb z c s hdim hint)
    (closedLimitInteriorPast_sliceSupport_eq_univ Q hfull hb z _)

/-- The normalized and original source metrics have the genuine scalar
rescaling relation, with the underlying manifold definitionally unchanged. -/
theorem interiorScaledSourceRealization_metric {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (hfull : Q.times = Iic h) (hb : b < h)
    (z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩)
    (c : ℝ≥0) [NeZero c]
    (s : ((closedLimitInteriorPast Q hfull hb).rescaledPointedPair ⟨0, by simp⟩ z c).times)
    (hdim : ∀ x : (closedLimitStrictPast Q hfull).Slice
        (interiorRescaledPhysicalTime Q hfull hb z c s),
      (closedLimitStrictPast Q hfull).HasLocalDimension
        ⟨interiorRescaledPhysicalTime Q hfull hb z c s, x⟩ 4)
    (hint : (closedLimitStrictPast Q hfull).IsIntrinsicAt
      (interiorRescaledPhysicalTime Q hfull hb z c s)) :
    (interiorScaledSourceRealization Q hfull hb z c s hdim hint).model.metric =
      scaleMetric ((c : ℝ)^2) (sq_scale_pos (c := c))
        (interiorOriginalSourceRealization Q hfull hb z c s hdim hint).model.metric := rfl

end RicciFlow.VolumeDichotomy
