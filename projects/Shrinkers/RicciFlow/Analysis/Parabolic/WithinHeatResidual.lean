/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.WithinParameterDerivative
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Joint regularity of the heat residual within the original time domain -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- The within-time heat residual preserves joint smoothness on any
unique-differentiability time set. No compactness, kernel, or flow equation
is needed, and nothing outside the original time domain is prescribed. -/
theorem contMDiffOn_heat_residual_within
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g z.1).inner z.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => derivWithin (fun t => u t z.2) J z.1 -
        laplacian (LeviCivita (g z.1)) (g z.1) (u z.1) z.2) (J ×ˢ univ) := by
  have hD := hu.derivWithin_fst hJ (m := ∞) (by simp)
  have hL := contMDiffOn_laplacian_of_joint_metric_within_normed g hg hu
  intro z hz
  exact (hD z hz).sub (hL z hz)

end RicciFlow.Analysis.Parabolic
