/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Geometry.Operator.Family.WithinRegularity
import DifferentialGeometry.Bundle.PartialMfderiv.TimeDerivativeWithin

/-!
# The scalar parabolic residual on a closed time domain

Time derivatives are taken within the prescribed set. Thus the residual
retains its smooth one-sided values at the endpoints, regardless of the
metric and function values outside the time domain.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter DifferentialGeometry
open scoped Topology Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
section General
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual scalar operator `partial_r - Delta_{g_r}`, using the derivative
within `J` in its time variable. -/
def parabolicResidualWithin (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (u : ℝ → M → ℝ) : ℝ → M → ℝ :=
  fun r y => derivWithin (fun q => u q y) J r - sliceLaplacian g r (u r) y

/-- At an interior time the within-domain residual is the ordinary residual. -/
theorem parabolicResidualWithin_eq (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ)
    (u : ℝ → M → ℝ) {r : ℝ} (hr : J ∈ 𝓝 r) (y : M) :
    parabolicResidualWithin g J u r y =
      deriv (fun q => u q y) r - sliceLaplacian g r (u r) y := by
  rw [parabolicResidualWithin, derivWithin_of_mem_nhds hr]

end General

section Regularity
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- Smooth metric coefficients and scalar data give a jointly smooth actual
parabolic residual on every time set with unique differentiation. -/
theorem contMDiffOn_parabolicResidualWithin
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hJ : UniqueDiffOn ℝ J) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (parabolicResidualWithin g J u)) (J ×ˢ univ) := by
  exact (hu.time_derivWithin hJ (by simp)).sub
    (RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within g hg hu)

/-- On a compact time set and compact manifold, the actual within-domain
parabolic residual has one uniform nonnegative bound. -/
theorem exists_bound_parabolicResidualWithin [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hJ : UniqueDiffOn ℝ J) (hJc : IsCompact J) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ)) :
    ∃ C ≥ 0, ∀ r ∈ J, ∀ y : M, ‖parabolicResidualWithin g J u r y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hJc.prod isCompact_univ).exists_bound_of_continuousOn
    (contMDiffOn_parabolicResidualWithin g hg hJ u hu).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun r hr y =>
    (hC (r, y) ⟨hr, mem_univ _⟩).trans (le_max_left _ _)⟩

end Regularity
end RicciFlow.Analysis.Heat.Evolving
