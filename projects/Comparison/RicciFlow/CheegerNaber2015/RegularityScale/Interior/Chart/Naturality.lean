/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.CoordinateMetric
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalWeightedHessian
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalPullback
import DifferentialGeometry.Geometry.Curvature.LocalPullbackRicci
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # Naturality of local differential operators in the harmonic parametrization -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection
  Geometry.Curvature Tensor0SBundle

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {r : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M}

instance coordinateBall.instSigmaCompactSpace (n : ℕ) (r : ℝ) :
    SigmaCompactSpace (coordinateBall n r) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (𝓡 n) Metric.isOpen_ball)

/-- The chart map is a local diffeomorphism with target the original manifold. -/
theorem IsChart.localDiffeomorph (h : IsChart g o r φ) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (fun z : coordinateBall n r => φ z) :=
  isLocalDiffeomorph_restrict_open (coordinateBall n r)
    (fun z => ⟨h.coordinateDiffeomorph, z.property, fun _ _ => rfl⟩)

theorem IsChart.mfderiv_param (h : IsChart g o r φ) (z : coordinateBall n r)
    (v : TangentSpace (𝓡 n) z) :
    mfderiv (𝓡 n) (𝓡 n) (fun w : coordinateBall n r => φ w) z v =
      mfderiv (𝓡 n) (𝓡 n) φ (z : Coordinates n) v := by
  have hcomp := mfderiv_comp (I' := 𝓡 n) z
    ((h.smooth.contMDiffAt (Metric.isOpen_ball.mem_nhds z.property)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓡 n) (n := ∞) (U := coordinateBall n r)).mdifferentiableAt
      (by simp))
  apply (congrArg (fun A => A v) hcomp).trans
  change mfderiv (𝓡 n) (𝓡 n) φ (z : Coordinates n)
    (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : coordinateBall n r → Coordinates n) z v) = _
  rw [mfderiv_subtype_val_apply]

variable [T2Space M]

theorem IsChart.coordinateMetric_eq_localPull (h : IsChart g o r φ) :
    h.coordinateMetric =
      localPullMetric g (fun z : coordinateBall n r => φ z) h.localDiffeomorph := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  rw [h.coordinateMetric_inner z v w, localPullMetric_inner, h.mfderiv_param, h.mfderiv_param]

theorem IsChart.normGradSq_param (h : IsChart g o r φ) {F : M → ℝ}
    (z : coordinateBall n r) (hF : MDifferentiableAt (𝓡 n) 𝓘(ℝ) F (φ z)) :
    normGradSqFun h.coordinateMetric (fun y : coordinateBall n r => F (φ y)) z =
      normGradSqFun g F (φ z) := by
  rw [h.coordinateMetric_eq_localPull]
  exact normGradSqFun_localPull g _ h.localDiffeomorph F z hF

theorem IsChart.ricci_param (h : IsChart g o r φ) (z : coordinateBall n r)
    (v w : TangentSpace (𝓡 n) z) :
    ricciTensor h.coordinateMetric z v w =
      ricciTensor g (φ z) (mfderiv (𝓡 n) (𝓡 n) φ (z : Coordinates n) v)
        (mfderiv (𝓡 n) (𝓡 n) φ (z : Coordinates n) w) := by
  rw [h.coordinateMetric_eq_localPull, ricciTensor_localPullMetric, h.mfderiv_param,
    h.mfderiv_param]

variable [SigmaCompactSpace M]

theorem IsChart.laplacian_param (h : IsChart g o r φ) {F : M → ℝ}
    (hF : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ F (φ '' Metric.ball 0 r))
    (z : coordinateBall n r) :
    laplacian (LeviCivita h.coordinateMetric) h.coordinateMetric
      (fun y : coordinateBall n r => F (φ y)) z = laplacian (LeviCivita g) g F (φ z) := by
  rw [h.coordinateMetric_eq_localPull]
  exact laplacian_localPull_of_contMDiffOn g _ h.localDiffeomorph
    h.coordinateDiffeomorph.open_target hF z ⟨z, z.property, rfl⟩

theorem IsChart.hessFun_param (h : IsChart g o r φ) {F : M → ℝ}
    (hF : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ F (φ '' Metric.ball 0 r))
    (z : coordinateBall n r) (v w : TangentSpace (𝓡 n) z) :
    hessFun h.coordinateMetric (fun y : coordinateBall n r => F (φ y)) z v w =
      hessFun g F (φ z) (mfderiv (𝓡 n) (𝓡 n) φ (z : Coordinates n) v)
        (mfderiv (𝓡 n) (𝓡 n) φ (z : Coordinates n) w) := by
  let P := fun y : coordinateBall n r => φ y
  have hx : φ z ∈ φ '' Metric.ball 0 r := ⟨z, z.property, rfl⟩
  obtain ⟨f, hf, hfg⟩ := exists_smooth_germ h.coordinateDiffeomorph.open_target hx hF
  have hfgP : (f ∘ P) =ᶠ[𝓝 z] (F ∘ P) :=
    hfg.comp_tendsto h.localDiffeomorph.contMDiff.continuous.continuousAt
  change hessFun h.coordinateMetric (F ∘ P) z v w = _
  rw [← hessFun_congr _ hfgP, ← hessFun_congr g hfg, h.coordinateMetric_eq_localPull]
  exact (hessFun_localPull g P h.localDiffeomorph ⟨f, hf⟩ z v w).trans (by
    simp only [P, h.mfderiv_param]
    rfl)

theorem IsChart.normSq_hessian_param (h : IsChart g o r φ) {F : M → ℝ}
    (hF : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ F (φ '' Metric.ball 0 r))
    (z : coordinateBall n r) :
    normSq0S h.coordinateMetric z 2
      (hessTensorAt h.coordinateMetric (fun y : coordinateBall n r => F (φ y)) z) =
      normSq0S g (φ z) 2 (hessTensorAt g F (φ z)) := by
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g (φ z)
  let A := h.localDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z
  let b := B.map A.symm.toLinearEquiv
  have hb (i) : mfderiv (𝓡 n) (𝓡 n) φ (z : Coordinates n) (b i) = B i := by
    rw [← h.mfderiv_param, ← h.localDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact A.apply_symm_apply _
  have hbp (i j) : h.coordinateMetric.inner z (b i) (b j) = if i = j then 1 else 0 := by
    rw [h.coordinateMetric_inner z (b i) (b j), hb, hb, hB]
  rw [normSq_hessTensorAt_eq_sum_sq_of_orthonormalBasis _ _ _ b hbp,
    normSq_hessTensorAt_eq_sum_sq_of_orthonormalBasis _ _ _ B hB]
  simp only [h.hessFun_param hF, hb]

end DifferentialGeometry.HarmonicRadius
