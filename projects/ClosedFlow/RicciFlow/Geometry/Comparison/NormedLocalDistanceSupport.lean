/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.LocalDistanceSupport
import RicciFlow.Geometry.Metric.RicciModelChange
import RicciFlow.Geometry.Metric.Family.ModelChange

/-! # Local distance supports in the original arbitrary normed model -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Comparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The actual local Calabi distance support in the original normed model.
Identity model change preserves the function, distance, gradient energy,
Laplacian, completeness and exact local Ricci bound. -/
theorem reference_local_distance_support_normed
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {κ R : ℝ} (hκ : 0 ≤ κ) (o x : M)
    (hox : o ≠ x) (hx : x ∈ riemannianBallOf g o R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R) (-κ)) :
    ∃ ρ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ρ x ∧
      ρ x = (riemannianEDistOf g o x).toReal ∧
      (∀ᶠ y in 𝓝 x, (riemannianEDistOf g o y).toReal ≤ ρ y) ∧
      g.inner x (gradientFun g ρ x) (gradientFun g ρ x) = 1 ∧
      laplacian (LeviCivita g) g ρ x ≤
        2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / (riemannianEDistOf g o x).toReal +
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.sqrt κ := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F (by simp [F])).toContinuousLinearEquiv
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E := by simp [F]
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [hdim]; omega⟩
  let := boundaryless_modelChange (I := I) e
  let Q := modelChangeMetric e g
  let Φ : M ≃ₘ⟮I, I.transContinuousLinearEquiv e⟯ M :=
    e.toTransContinuousLinearEquiv I M
  have hcompleteQ : RiemannianMetricComplete Q :=
    RiemannianMetricComplete.pullbackCross g Φ.symm hcomplete
  have hball : riemannianBallOf Q o R = riemannianBallOf g o R := by
    ext y
    simp only [riemannianBallOf, mem_ofPred_eq, Q, modelChangeMetric_edist]
  have hric : ricciBoundedBelowOn Q (riemannianBallOf Q o R) (-κ) := by
    rw [hball]
    exact modelChangeMetric_ricci_lower e g hRic
  obtain ⟨ρ, hρQ, hρx, hupper, hgrad, hlap⟩ := reference_local_distance_support Q
    hcompleteQ hκ o x hox (hball.symm ▸ hx) hric
  have hρ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ρ x := by
    exact hρQ.comp x Φ.contMDiff.contMDiffAt
  refine ⟨ρ, hρ, ?_, ?_, ?_, ?_⟩
  · simpa only [Q, modelChangeMetric_edist] using hρx
  · simpa only [Q, modelChangeMetric_edist] using hupper
  · simpa only [Q, modelChangeMetric_gradient_energy e g
      (hρ.mdifferentiableAt (by simp))] using hgrad
  · simpa only [Q, modelChangeMetric_laplacian e g (hρ.of_le (by simp)),
      modelChangeMetric_edist, hdim] using hlap

end RicciFlow.Geometry.Comparison
