/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OpenDistanceEmbedding
import RicciFlow.Geometry.Manifold.IsolatedPoints
import RicciFlow.Bamler.MetricFlow.LeftAccumulationTime
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PointedLimits
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.CylinderInvariants
import DifferentialGeometry.Geometry.Curvature.OpenEmbeddingPullback
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! # The metric of an actual regular chart inside a round tangent slice

A metric-space identification of a slice suffices to determine the smooth
metric on every regular chart of that slice. The proof uses both the open
image of the actual chart and its local length-distance identity.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open Bamler Bamler.MetricFlow RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open scoped ENNReal Topology Manifold ContDiff
universe u
namespace BryantBlueprint
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Any regular chart in a round negative-time slice has dimension four and
is mapped by the given distance identification to a smooth metric-preserving
open part of the actual shrinking cylinder. -/
theorem regularChart_round_slice_of_leftAccumulation (φ : F.RegularChart)
    (t : φ.times) (ht : (t : ℝ) < 0)
    (hacc : IsLeftAccumulationTime I t) (e : F.Slice ⟨t, φ.times_subset t.2⟩ ≃ RoundCylinder)
    (he : ∀ x y, edist x y = cylinderSliceEDist ⟨t, ht⟩ (e x) (e y)) (p : φ.Carrier) :
    let χ := e ∘ φ.slice t
    φ.dim = 4 ∧ IsLocalDiffeomorph (𝓡 φ.dim) Cyl ∞ χ ∧
      ∀ y (v w : TangentSpace (𝓡 φ.dim) y), (cylinderSliceMetric ⟨t, ht⟩).inner (χ y)
        (mfderiv (𝓡 φ.dim) Cyl χ y v) (mfderiv (𝓡 φ.dim) Cyl χ y w) =
          (φ.metric t).inner y v w := by
  let σ : Iio (0 : ℝ) := ⟨t, ht⟩
  let χ := e ∘ φ.slice t
  have heo : Topology.IsOpenEmbedding e := by
    let : ConnectedSpace RoundLink := by
      apply isConnected_iff_connectedSpace.mp
      apply isConnected_sphere
      · rw [← Module.finrank_eq_rank]
        simp [Euc]
      · norm_num
    let m := DifferentialGeometry.SmoothRiemannianMetric.toPseudoMetricSpace (cylinderSliceMetric σ)
    let : PseudoEMetricSpace RoundCylinder := m.toPseudoEMetricSpace
    let E : F.Slice ⟨t, φ.times_subset t.2⟩ ≃ᵢ RoundCylinder := ⟨e, fun x y => (he x y).symm⟩
    exact E.toHomeomorph.isOpenEmbedding
  have ho : Topology.IsOpenEmbedding χ :=
    heo.comp (φ.isOpenEmbedding_slice_of_leftAccumulation t hacc)
  have hn : φ.dim ≠ 0 := by
    intro hz
    have hop := isOpenMap_snd _ (ho.isOpenMap _ (isOpen_singleton_of_eq_zero hz p))
    rw [image_singleton, image_singleton] at hop
    exact not_isOpen_singleton _ hop
  let : NeZero (Module.finrank ℝ (Euc φ.dim)) := ⟨by simpa using hn⟩
  have htarget : Module.finrank ℝ (Euc 3 × ℝ) = 4 := by simp [Module.finrank_prod]
  let : NeZero (Module.finrank ℝ (Euc 3 × ℝ)) := ⟨by rw [htarget]; norm_num⟩
  have hlocal (y : φ.Carrier) : ∃ V ∈ 𝓝 y, ∀ a ∈ V, ∀ b ∈ V,
      riemannianEDistOf (cylinderSliceMetric σ) (χ a) (χ b) =
        riemannianEDistOf (φ.metric t) a b := by
    obtain ⟨V, hv, h⟩ := φ.localIsometry t y
    exact ⟨V, hv, fun a ha b hb => (he _ _).symm.trans (h a ha b hb)⟩
  have hr := localDiffeomorph_and_metric_of_open_distance_embedding
    (φ.metric t) (cylinderSliceMetric σ) χ ho p hlocal
  exact ⟨by simpa only [finrank_euclideanSpace_fin, htarget] using hr.1, hr.2⟩

/-- At every actual regular point of this slice the scalar curvature equals
the scalar curvature of the time-dependent round product tensor. -/
theorem regularChart_scalar_of_round_slice_of_leftAccumulation (φ : F.RegularChart)
    (t : φ.times) (ht : (t : ℝ) < 0)
    (hacc : IsLeftAccumulationTime I t) (e : F.Slice ⟨t, φ.times_subset t.2⟩ ≃ RoundCylinder)
    (he : ∀ x y, edist x y = cylinderSliceEDist ⟨t, ht⟩ (e x) (e y)) (p : φ.Carrier) :
    DifferentialGeometry.Geometry.Curvature.metricScalarAt (φ.metric t) p = 6 / (-4 * (t : ℝ)) := by
  let σ : Iio (0 : ℝ) := ⟨t, ht⟩
  let χ := e ∘ φ.slice t
  obtain ⟨hdim, hχ, hinner⟩ := regularChart_round_slice_of_leftAccumulation φ t ht hacc e he p
  let : NeZero (Module.finrank ℝ (Euc φ.dim)) := ⟨by simp [hdim, Euc]⟩
  have hinj : Function.Injective χ := e.injective.comp (φ.injective_slice t)
  let g := cylinderSliceMetric σ
  have hpull : pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric 1 zero_lt_one g) χ hχ hinj =
      φ.metric t := by
    ext y v w
    rw [pullbackMetricOfInjectiveLocalDiffeomorph_inner, scaleMetric_inner, one_mul]
    exact hinner y v w
  have hs := metricScalarAt_pullbackMetricOfInjectiveLocalDiffeomorph_scale
    g χ hχ hinj 1 zero_lt_one p
  rw [hpull, div_one] at hs
  exact hs.trans (BryantLaw.scalar_shrinking_cylinder (show 0 < -4 * (t : ℝ) by linarith) (χ p))

section FullTimeDomain
variable {P : MetricFlow.{u} (Iic (0 : ℝ))}

/-- The smooth identification on the supported time domain of an ancient tangent. -/
theorem regularChart_round_slice (φ : P.RegularChart)
    (t : φ.times) (ht : (t : ℝ) < 0) (e : P.Slice ⟨t, φ.times_subset t.2⟩ ≃ RoundCylinder)
    (he : ∀ x y, edist x y = cylinderSliceEDist ⟨t, ht⟩ (e x) (e y)) (p : φ.Carrier) :
    let χ := e ∘ φ.slice t
    φ.dim = 4 ∧ IsLocalDiffeomorph (𝓡 φ.dim) Cyl ∞ χ ∧
      ∀ y (v w : TangentSpace (𝓡 φ.dim) y), (cylinderSliceMetric ⟨t, ht⟩).inner (χ y)
        (mfderiv (𝓡 φ.dim) Cyl χ y v) (mfderiv (𝓡 φ.dim) Cyl χ y w) =
          (φ.metric t).inner y v w :=
  regularChart_round_slice_of_leftAccumulation φ t ht (isLeftAccumulationTime_Iic ht.le) e he p

/-- Scalar curvature on the full time domain of an ancient tangent. -/
theorem regularChart_scalar_of_round_slice (φ : P.RegularChart)
    (t : φ.times) (ht : (t : ℝ) < 0) (e : P.Slice ⟨t, φ.times_subset t.2⟩ ≃ RoundCylinder)
    (he : ∀ x y, edist x y = cylinderSliceEDist ⟨t, ht⟩ (e x) (e y)) (p : φ.Carrier) :
    metricScalarAt (φ.metric t) p = 6 / (-4 * (t : ℝ)) :=
  regularChart_scalar_of_round_slice_of_leftAccumulation φ t ht
    (isLeftAccumulationTime_Iic ht.le) e he p

end FullTimeDomain

end BryantBlueprint
