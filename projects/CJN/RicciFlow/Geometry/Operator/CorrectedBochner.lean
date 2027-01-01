/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.JetRegularity
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! The actual scalar Bochner identity with the full corrected jet energy. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Scalar Bochner with the actual tensor Hessian, signed Ricci curvature and
explicit correction. No Ricci bound is required for this identity. -/
theorem laplacian_normGradSq_eq_correctedJetEnergy
    (g : SmoothRiemannianMetric I M) {w : M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (κ : ℝ) (x : M) :
    laplacian (LeviCivita g) g (normGradSqFun g w) x =
      2 * correctedJetEnergy g κ x (hessTensorAt g w x) (gradFun g w x) +
      2 * g.inner x (gradFun g w x)
        (gradFun g (laplacian (LeviCivita g) g w) x) -
      4 * κ * normGradSqFun g w x := by
  have hG := normGradSqFun_contMDiff g hw
  have hL : (ΔG g ⟨w, hw⟩ : M → ℝ) = laplacian (LeviCivita g) g w := by
    funext y
    exact (laplacian_levi_eq g hw y).symm
  have hnorm : normSq0S g x 2 (hessTensorAt g w x) = chartHessFrobeniusSq g w x := by
    rw [hessTensorAt_eq_hessianSec g hw]
    exact hessSec_normSq g hw x
  have hb := bochner_pointwise_concrete_metric g hw x
  rw [← laplacian_levi_eq g hG x, hL, ← hnorm] at hb
  rw [hb]
  unfold correctedJetEnergy correctedRicciQuadratic normGradSqFun
  ring

end RicciFlow.Geometry.Operator
