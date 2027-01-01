/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.OriginalMovingNormalChart
import RicciFlow.Geometry.Manifold.MovingCoordinateMetric
import RicciFlow.Geometry.Exponential.OriginalNormalGauss
import RicciFlow.Analysis.Integration.Measure.OpenInnerProductDensity

/-! # Actual normal slice metric, Gauss identity and exact Jacobian -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Exponential RicciFlow.Geometry.Manifold
open RicciFlow.Analysis.Integration.Measure
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F}
  {g : ℝ → SmoothRiemannianMetric I M}
  {f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2}
  {A : Set (ℝ × M)} {r : ℝ}

private local instance (U : TopologicalSpace.Opens F) : LocallyCompactSpace U :=
  U.isOpen.locallyCompactSpace

/-- The canonical volume ratio of the actual normal pullback metric is the
original exponential's actual orthonormal Gram determinant. -/
theorem OriginalMovingNormalChart.sliceMetric_density
    (d : OriginalMovingNormalChart b g f A r) (p : ℝ × M)
    (v : d.moving.sliceDomain p) :
    riemannianVolumeDensity
      ((euclideanMetric (E := F)).restrictOpen (d.moving.sliceDomain p))
      (d.moving.sliceMetric (g p.1) p) v = originalNormalDensity b f g p v := by
  rw [riemannianVolumeDensity_openInnerProduct _ _ b v]
  unfold originalNormalDensity
  congr 1
  congr 1
  ext i j
  exact d.moving.sliceMetric_inner (g p.1) p v (b i) (b j)

/-- The actual original normal Jacobian is positive on the same open slice. -/
theorem OriginalMovingNormalChart.density_pos
    (d : OriginalMovingNormalChart b g f A r) (p : ℝ × M)
    (v : d.moving.sliceDomain p) : 0 < originalNormalDensity b f g p v := by
  rw [← d.sliceMetric_density p v]
  exact riemannianVolumeDensity_pos _ _ v

/-- The actual original Gram determinant is smooth in its normal vector,
proved through the genuine pullback metric on its open domain. -/
theorem OriginalMovingNormalChart.density_contDiffAt
    (d : OriginalMovingNormalChart b g f A r) (p : ℝ × M)
    (v : d.moving.sliceDomain p) : ContDiffAt ℝ ∞ (originalNormalDensity b f g p) (v : F) := by
  have hs := riemannianVolumeDensity_contMDiff
    ((euclideanMetric (E := F)).restrictOpen (d.moving.sliceDomain p))
    (d.moving.sliceMetric (g p.1) p)
  have he : riemannianVolumeDensity
      ((euclideanMetric (E := F)).restrictOpen (d.moving.sliceDomain p))
      (d.moving.sliceMetric (g p.1) p) =
      fun w : d.moving.sliceDomain p => originalNormalDensity b f g p w :=
    funext (d.sliceMetric_density p)
  rw [he] at hs
  exact (contMDiffAt_subtype_iff.mp (hs v)).contDiffAt

/-- Gauss lemma is an identity for the actual pulled-back normal metric,
throughout the same genuine normal domain. -/
theorem OriginalMovingNormalChart.sliceMetric_gauss [I.Boundaryless]
    (d : OriginalMovingNormalChart b g f A r) (p : ℝ × M)
    (v : d.moving.sliceDomain p) (w : F) :
    (d.moving.sliceMetric (g p.1) p).inner v (v : F) w = ⟪(v : F), w⟫_ℝ := by
  have hv : (p, (v : F)) ∈ d.moving.graph.source := v.property
  have hp : p ∈ A := by
    have hh := hv
    rw [d.source_eq] at hh
    exact hh.1
  exact (d.moving.sliceMetric_inner (g p.1) p v (v : F) w).trans
    (originalNormalMap_gauss b f g p (d.orthonormal p hp) (d.domain (p, v) hv) w)

end RicciFlow.Geometry.Metric.Family
