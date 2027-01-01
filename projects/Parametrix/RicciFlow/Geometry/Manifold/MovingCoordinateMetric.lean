/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.MovingCoordinateSlice
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback

/-! # The actual metric and Laplacian on a moving coordinate slice -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
namespace RicciFlow.Geometry.Manifold
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Y : (ℝ × M) × F → M}

/-- The genuine open domain of the fixed-time, fixed-pole coordinate map. -/
def MovingCoordinateChart.sliceDomain (d : MovingCoordinateChart (I := I) Y)
    (p : ℝ × M) : TopologicalSpace.Opens F := ⟨(d.slice p).source, (d.slice p).open_source⟩

/-- The genuine geometric image of the open coordinate domain. -/
def MovingCoordinateChart.sliceImage (d : MovingCoordinateChart (I := I) Y)
    (p : ℝ × M) : TopologicalSpace.Opens M :=
  ⟨(d.slice p) '' (d.sliceDomain p : Set F), image_opens_isOpen (d.slice p) (Subset.refl _)⟩

/-- The actual slice restricted to its open domain and image is a diffeomorphism. -/
def MovingCoordinateChart.sliceDiffeomorph (d : MovingCoordinateChart (I := I) Y)
    (p : ℝ × M) : d.sliceDomain p ≃ₘ⟮𝓘(ℝ, F), I⟯ d.sliceImage p :=
  PartialDiffeomorph.toOpensDiffeo (d.slice p) (Subset.refl _)

variable [T2Space M]

/-- The moving-coordinate metric is the pullback of the original metric,
restricted to the actual geometric image. -/
def MovingCoordinateChart.sliceMetric (d : MovingCoordinateChart (I := I) Y)
    (g : SmoothRiemannianMetric I M) (p : ℝ × M) :
    SmoothRiemannianMetric 𝓘(ℝ, F) (d.sliceDomain p) :=
  Diffeomorph.pullbackMetricCross (g.restrictOpen (d.sliceImage p)) (d.sliceDiffeomorph p)

/-- The pulled-back inner product uses exactly the spatial differential of Y. -/
theorem MovingCoordinateChart.sliceMetric_inner (d : MovingCoordinateChart (I := I) Y)
    (g : SmoothRiemannianMetric I M) (p : ℝ × M) (v : d.sliceDomain p)
    (a b : TangentSpace 𝓘(ℝ, F) v) :
    (d.sliceMetric g p).inner v a b = g.inner (Y (p, v))
      (mfderiv 𝓘(ℝ, F) I (fun w => Y (p, w)) v a)
      (mfderiv 𝓘(ℝ, F) I (fun w => Y (p, w)) v b) := by
  rw [MovingCoordinateChart.sliceMetric, Diffeomorph.pullbackMetricCross_inner]
  change g.inner (Y (p, v))
    (mfderiv 𝓘(ℝ, F) I (d.sliceDiffeomorph p) v a)
    (mfderiv 𝓘(ℝ, F) I (d.sliceDiffeomorph p) v b) = _
  rw [show mfderiv 𝓘(ℝ, F) I (d.sliceDiffeomorph p) v a =
      mfderiv 𝓘(ℝ, F) I (d.slice p) (v : F) a from
    PartialDiffeomorph.mfderiv_toOpensDiffeo (d.slice p) (Subset.refl _) v a]
  rw [show mfderiv 𝓘(ℝ, F) I (d.sliceDiffeomorph p) v b =
      mfderiv 𝓘(ℝ, F) I (d.slice p) (v : F) b from
    PartialDiffeomorph.mfderiv_toOpensDiffeo (d.slice p) (Subset.refl _) v b]
  rfl

variable [BoundarylessManifold I M]

/-- Naturality of the actual Laplacian on the genuine open coordinate domain. -/
theorem MovingCoordinateChart.sliceMetric_laplacian (d : MovingCoordinateChart (I := I) Y)
    (g : SmoothRiemannianMetric I M) (p : ℝ × M) (v : d.sliceDomain p)
    {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f (Y (p, v))) :
    laplacian (LeviCivita (d.sliceMetric g p)) (d.sliceMetric g p)
      (fun w : d.sliceDomain p => f (Y (p, w))) v =
      laplacian (LeviCivita g) g f (Y (p, v)) := by
  change ContMDiffAt I 𝓘(ℝ, ℝ) 2 f
    ((d.sliceDiffeomorph p v : d.sliceImage p) : M) at hf
  have hf' : ContMDiffAt I 𝓘(ℝ, ℝ) 2
      (fun x : d.sliceImage p => f x) (d.sliceDiffeomorph p v) :=
    hf.comp (d.sliceDiffeomorph p v)
      (contMDiff_subtype_val (I := I) (U := d.sliceImage p)).contMDiffAt
  have hh := laplacian_pullbackCross (g.restrictOpen (d.sliceImage p))
    (d.sliceDiffeomorph p) hf'
  exact hh.trans (laplacian_restrictOpen_of_contMDiffAt g (d.sliceImage p)
    (x := d.sliceDiffeomorph p v) hf)

end RicciFlow.Geometry.Manifold
