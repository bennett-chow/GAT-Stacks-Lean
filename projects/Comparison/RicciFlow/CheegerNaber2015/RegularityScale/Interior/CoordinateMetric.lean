/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Ellipticity
import RicciFlow.CheegerNaber2015.RegularityScale.Manifold
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic
import DifferentialGeometry.Topology.Manifold.OpenSubtypeModel

/-! # The metric and curvature tensor on the harmonic coordinate domain -/

noncomputable section
open Manifold Set TopologicalSpace
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {r : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M}

/-- The exact Euclidean parameter domain in Definition 2.9. -/
def coordinateBall (n : ℕ) (r : ℝ) : Opens (Coordinates n) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩

def IsChart.coordinateDiffeomorph (h : IsChart g o r φ) :
    PartialDiffeomorph (𝓡 n) (𝓡 n) (Coordinates n) M ∞ where
  toFun := φ
  invFun := φ.symm
  source := Metric.ball 0 r
  target := φ '' Metric.ball 0 r
  map_source' x hx := ⟨x, hx, rfl⟩
  map_target' := by rintro _ ⟨z, hz, rfl⟩; rwa [φ.left_inv (h.source_subset hz)]
  left_inv' x hx := φ.left_inv (h.source_subset hx)
  right_inv' := by rintro _ ⟨z, hz, rfl⟩; rw [φ.left_inv (h.source_subset hz)]
  open_source := Metric.isOpen_ball
  open_target := φ.isOpen_image_of_subset_source Metric.isOpen_ball h.source_subset
  contMDiffOn_toFun := h.smooth
  contMDiffOn_invFun := h.smooth_inverse

variable [T2Space M]

/-- Smooth pullback metric on the whole coordinate ball. -/
def IsChart.coordinateMetric (h : IsChart g o r φ) :
    SmoothRiemannianMetric (𝓡 n) (coordinateBall n r) :=
  PartialDiffeomorph.pullbackMetricOn h.coordinateDiffeomorph (coordinateBall n r) Subset.rfl g

theorem IsChart.coordinateMetric_inner (h : IsChart g o r φ) (z : coordinateBall n r)
    (v w : Coordinates n) : h.coordinateMetric.inner z v w =
      g.inner (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z v) (mfderiv (𝓡 n) (𝓡 n) φ z w) :=
  PartialDiffeomorph.pullbackMetricOn_inner _ _ _ g z v w

theorem IsChart.coordinateMetric_single (h : IsChart g o r φ) (z : coordinateBall n r)
    (i j : Fin n) : h.coordinateMetric.inner z (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = coefficient g φ i j z := h.coordinateMetric_inner z _ _

theorem IsChart.coordinateMetric_curvature (h : IsChart g o r φ) (z : coordinateBall n r) :
    riemannCurvatureNorm h.coordinateMetric z = riemannCurvatureNorm g (φ z) := by
  let U := coordinateBall n r
  let Φ := h.coordinateDiffeomorph
  let V : Opens M := ⟨(Φ : Coordinates n → M) '' (U : Set (Coordinates n)),
    image_opens_isOpen Φ (show (U : Set (Coordinates n)) ⊆ Φ.source from Subset.rfl)⟩
  let e : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ V := PartialDiffeomorph.toOpensDiffeo Φ Subset.rfl
  change CheegerGromovCompactness.curvDerivNorm 0 (Diffeomorph.pullbackMetric (g.restrictOpen V) e)
    z = CheegerGromovCompactness.curvDerivNorm 0 g (φ z)
  rw [← Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
    PDE.RicciFlow.Perelman.KappaSolutions.curvDerivNorm_pullbackMetricCross,
    CheegerGromovCompactness.curvDerivNorm_restrictOpen]
  rfl

omit [T2Space M] in
/-- The first derivative in (7.12), with the scale factor kept explicit. -/
theorem IsChart.derivative_bound (h : IsChart g o r φ) {z : Coordinates n}
    (hz : z ∈ Metric.ball 0 r) (i j k : Fin n) :
    r * |fderiv ℝ (coefficient g φ i j) z (EuclideanSpace.single k 1)| ≤ 1 / 1000 := by
  let f (w : Coordinates n) := fderiv ℝ (coefficient g φ i j) w (EuclideanSpace.single k 1)
  have hp : ENNReal.ofReal |f z| ≤ uniformNormOn (Metric.ball 0 r) f :=
    le_iSup_of_le ⟨z, hz⟩ le_rfl
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 1000)).mp
  dsimp only [f] at hp
  rw [ENNReal.ofReal_mul h.radius_pos.le]
  exact (mul_le_mul' le_rfl hp).trans ((le_add_left le_rfl).trans (h.metric_bound i j k))

end DifferentialGeometry.HarmonicRadius
