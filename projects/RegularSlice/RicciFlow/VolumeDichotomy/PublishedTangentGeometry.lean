/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedNoncollapsedPresentation
import RicciFlow.VolumeDichotomy.TangentSmoothSlice
import RicciFlow.VolumeDichotomy.InteriorGaussianSplit
import RicciFlow.Bamler.MetricFlow.RegularPart

/-! The precise remaining published tangent-structure boundary. It applies to
arbitrary noncollapsed closed Ricci-flow limits, independently of any line or
factor in this project. Bamler III, arXiv:2009.03243v2, Theorem2.6,
Addendum2.7 and Theorem2.18(b,c) give the indicated actual metric-soliton,
regular-spacetime and shrinking-slice geometry. They are explicit hypotheses,
not axioms and not claims of formal proof of those published results. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The full strict past of a fully defined ancient limit, before taking any
based support. Its terminal original slice is never asserted to split. -/
def closedLimitStrictPast {h : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (hfull : Q.times = Iic h) : MetricFlow.{u} (Iio h) :=
  Q.flow.restrict (by rw [hfull]; exact Iio_subset_Iic_self)

/-- The actual full metric flow through a specified interior original time,
translated so that this full spatial slice has time zero. -/
abbrev closedLimitInteriorPast {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (hfull : Q.times = Iic h) (hb : b < h) :=
  interiorPastFlow (closedLimitStrictPast Q hfull) hb

/-- The same original pole, in the original limit spacetime. -/
def closedLimitInteriorPole {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (hfull : Q.times = Iic h) (hb : b < h)
    (z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩) : Q.flow.SpaceTime :=
  ⟨⟨b+0, by rw [hfull]; exact (by simpa using hb.le)⟩,z⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- The geometric data of a genuine tangent at an arbitrary original pole.
In particular no smoothness of the whole tangent is asserted unconditionally:
the smooth-slice realization requires metric regularity, later proved from
line retention. Gaussian detection is the general tangent criterion2.6. -/
structure ClosedLimitTangentGeometry {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h))
    (hfull : Q.times = Iic h) (hb : b < h)
    (z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩) where
  tangent : MetricFlowPair.{u} (Iic (0 : ℝ))
  scale : ℕ → ℝ≥0
  [scale_nonzero : ∀ n, NeZero (scale n)]
  scale_tendsto : Tendsto (fun n => (scale n : ℝ)) atTop atTop
  isTangent : (closedLimitInteriorPast Q hfull hb).IsTangentFlowAlong
    ⟨0, by simp⟩ z tangent scale
  all_times : tangent.times = Iic 0
  soliton : IsMetricSoliton (tangentNegativeFlow tangent) (tangentNegativeConjugate tangent)
  spatial_covers : TangentSpatialMinkowskiCoverStatement 4 tangent
  closed_presentation : ∃ L : ℝ,
    Nonempty (ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl (0 : ℝ)) L tangent)
  regular_spacetime : ∀ s : tangent.times, (s : ℝ) < 0 →
    ∀ x : tangent.flow.Slice s, IsMetricRegularPoint 4 x → tangent.flow.IsRegularPoint ⟨s,x⟩
  shrinking_slice : ∀ s : tangent.times, (s : ℝ) < 0 →
    (∀ x : tangent.flow.Slice s, IsMetricRegularPoint 4 x) →
    Nonempty (ShrinkerSliceRealization (I := 𝓡 4) (tangent.flow.Slice s))
  gaussian_detects_regular : ∀ s : tangent.times, (s : ℝ) < 0 →
    ∀ R : ShrinkerSliceRealization (I := 𝓡 4) (tangent.flow.Slice s),
      isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin 4))
        R.model.metric R.potential R.sigma →
        Q.flow.IsRegularPoint (closedLimitInteriorPole Q hfull hb z)

/-- Published general four-dimensional tangent structure for bona fide
noncollapsed closed limits. There is no splitting or project-specific factor
among its hypotheses or its unconditional conclusions. -/
def NoncollapsedClosedTangentGeometryStatement (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    (N : Type u) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] [CompactSpace N] : Prop :=
  Module.finrank ℝ E = 4 → ∀ {h : ℝ} (hh : 0 ≤ h) (L : ℝ)
    (Q : MetricFlowPair.{u} (Iic h)),
    Nonempty (ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q) →
    ∀ (hfull : Q.times = Iic h) {b : ℝ} (hb : b < h),
    ∀ z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩,
      Nonempty (ClosedLimitTangentGeometry (E := E) (N := N) Q hfull hb z)

/-- Actual line retention discharges the metric regularity hypothesis of
Theorem2.18. A whole smooth shrinking tangent slice is therefore produced,
not assumed at a singular source pole. -/
theorem ClosedLimitTangentGeometry.exists_smooth_shrinking_slice
    {h b : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {hfull : Q.times = Iic h} {hb : b < h}
    {z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩}
    (D : ClosedLimitTangentGeometry (E := E) (N := N) Q hfull hb z)
    (L : AncientGaussianSplit (closedLimitInteriorPast Q hfull hb))
    (hH : (closedLimitInteriorPast Q hfull hb).IsHConcentrated (bamlerHn 4))
    (s : D.tangent.times) (hs : (s : ℝ) < 0) :
    Nonempty (ShrinkerSliceRealization (I := 𝓡 4) (D.tangent.flow.Slice s)) := by
  let : ∀ n, NeZero (D.scale n) := D.scale_nonzero
  exact D.shrinking_slice s hs
    (L.tangent_metricRegular_all_negative_slices z D.tangent D.scale hH D.isTangent
      4 D.spatial_covers D.soliton s hs)

end RicciFlow.VolumeDichotomy
