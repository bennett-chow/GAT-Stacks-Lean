/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentSmoothSlice
import RicciFlow.VolumeDichotomy.TangentStandardFamily
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

/-! Genuine smooth slice realizations under the native metric-flow distance
rescaling. The smooth metric is multiplied by the square of the exact native
length scale. This preserves the actual underlying smooth source manifold. -/
noncomputable section
open Bundle Manifold Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Riemannian
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal
universe u uE uH
namespace RicciFlow.VolumeDichotomy
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

namespace RiemannianSliceRealization
variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    (R : RiemannianSliceRealization (I := I) X)

/-- Transport along an actual slice isometry changes no smooth metric. -/
def isometricImage (e : X ≃ᵢ Y) : RiemannianSliceRealization (I := I) Y where
  model := R.model
  identify := R.identify.trans e.toEquiv
  edist_eq x y := (e.isometry.edist_eq _ _).trans (R.edist_eq x y)

/-- Native distance scaling by c is precisely actual smooth metric scaling
by c squared. The underlying manifold and chosen basepoint are unchanged. -/
def scaled (c : ℝ≥0) [NeZero c] : RiemannianSliceRealization (I := I) (ScaledMetric c X) where
  model := {
    M := R.model.M
    basepoint := R.model.basepoint
    metric := scaleMetric ((c : ℝ)^2) (sq_pos_of_pos (NNReal.coe_pos.mpr
      (pos_iff_ne_zero.mpr (NeZero.ne c)))) R.model.metric }
  identify := R.identify.trans (ScaledMetric.equiv c X)
  edist_eq x y := by
    change (c : ℝ≥0∞) * edist (R.identify x) (R.identify y) =
      riemannianEDistOf (scaleMetric ((c : ℝ)^2)
        (sq_pos_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne c))))
        R.model.metric) x y
    rw [R.edist_eq, edistOf_scale,
      Real.sqrt_sq (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal]

end RiemannianSliceRealization

/-- When the original intrinsic support is the whole slice, its actual
support inclusion is a surjective isometry, not a new geometric hypothesis. -/
def intrinsicSupportSliceIsometry
    {J : Set ℝ} (G : MetricFlow.{u} J) (s : J) (hs : G.sliceSupport s = univ) :
    G.Slice s ≃ᵢ G.supportFlow.Slice s where
  toEquiv := {
    toFun x := ⟨x, hs.symm ▸ mem_univ x⟩
    invFun := Subtype.val
    left_inv _ := rfl
    right_inv _ := rfl }
  isometry_toFun _ _ := rfl

/-- At a genuine actual time of a based rescaling, the smooth realization is
constructed from that of the full original slice and its intrinsic support.
The result uses the exact native support subtype and parabolic old clock. -/
def rescaledPointedSliceRealization
    {J : Set ℝ} (G : MetricFlow.{u} J) (b : J) (z : G.Slice b)
    (c : ℝ≥0) [NeZero c]
    (s : (G.rescaledPointedPair b z c).times)
    (R : RiemannianSliceRealization (I := I)
      (G.Slice ⟨parabolicPreTime s, (parabolicPreTime s).property.1⟩))
    (hsupport : G.sliceSupport ⟨parabolicPreTime s, (parabolicPreTime s).property.1⟩ = univ) :
    RiemannianSliceRealization (I := I) ((G.rescaledPointedPair b z c).flow.Slice s) :=
  (R.isometricImage (intrinsicSupportSliceIsometry G _ hsupport)).scaled c

end RicciFlow.VolumeDichotomy
