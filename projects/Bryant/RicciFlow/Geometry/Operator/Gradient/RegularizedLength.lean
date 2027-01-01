/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Joint smoothness of the regularized gradient length -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]

/-- Regularization preserves joint smoothness on the original time set,
including at critical points and at its time endpoints. -/
theorem sqrt_gradient_energy_contMDiffOn_family
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (J ×ˢ univ))
    {η : ℝ} (hη : 0 < η) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => Real.sqrt (normGradSqFun (g p.1) (u p.1) p.2 + η))
      (J ×ˢ univ) := by
  have hq := RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
    g hg hu
  intro p hp
  have hpos := add_pos_of_nonneg_of_pos (normGradSqFun_nonneg (g p.1) (u p.1) p.2) hη
  exact (Real.contDiffAt_sqrt hpos.ne').comp_contMDiffWithinAt
    (f := fun z : ℝ × M => normGradSqFun (g z.1) (u z.1) z.2 + η)
    ((hq p hp).add (contMDiffWithinAt_const (c := η)))

end DifferentialGeometry.Geometry.Operator
