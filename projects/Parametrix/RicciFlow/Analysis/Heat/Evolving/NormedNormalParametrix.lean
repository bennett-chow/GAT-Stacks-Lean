/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixClassical
import RicciFlow.Geometry.Metric.Family.ModelChange
import RicciFlow.Geometry.Manifold.IdentityModel

/-! # The actual finite normal formula in the original normed model -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual finite normal-distance formula, with no inner-product
assumption on the original model norm. The normal-domain indicator excludes
infinite distances between components. -/
def intrinsicNormalParametrix (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M)))
    (ρ : ℝ) (N : ℕ) (s : ℝ) (q : ℝ × (M × M)) : ℝ :=
  D.indicator (fun v => Real.smoothCutoff (ρ ^ 2) (4 * ρ ^ 2)
    ((riemannianEDistOf (g v.1) v.2.1 v.2.2).toReal ^ 2)) q *
    (gaussianPhase (Module.finrank ℝ E) (q.1 - s)
      ((riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) *
      ∑ j ∈ Finset.range (N + 1), (q.1 - s) ^ j * ψ j q)

/-- The actual causal differential residual of that original-metric formula. -/
def intrinsicNormalResidual (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ)
    (x y : ℝ × M) : ℝ :=
  if y.1 < x.1 then
    coefficientHeatOperator g Q (intrinsicNormalParametrix g ψ D ρ N y.1) (x.1, y.2, x.2)
  else 0

/-- The intrinsic residual includes the exact zero equal-time face. -/
theorem intrinsicNormalResidual_causal
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ)
    (x y : ℝ × M) (hxy : x.1 ≤ y.1) : intrinsicNormalResidual g Q ψ D ρ N x y = 0 := by
  simp only [intrinsicNormalResidual, not_lt.mpr hxy, ite_false]

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [T2Space M]

omit [FiniteDimensional ℝ E] in
/-- A Euclidean model realization gives exactly the original normal-distance
formula, with the same dimension, coefficients, domain, radius and times. -/
theorem normalParametrix_modelChange (e : E ≃L[ℝ] F)
    (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ)
    (s : ℝ) (q : ℝ × (M × M)) :
    normalParametrix (fun t => modelChangeMetric e (g t)) ψ D ρ N s q =
      intrinsicNormalParametrix g ψ D ρ N s q := by
  simp only [normalParametrix, normalCutoff, normalGaussianSum, intrinsicNormalParametrix,
    modelChangeMetric_edist, ← e.toLinearEquiv.finrank_eq]

variable [I.Boundaryless]

/-- At every genuine positive-gap C2 spatial slice, model change preserves
exactly the original differential residual, including its potential sign. -/
theorem normalResidualKernel_modelChange (e : E ≃L[ℝ] F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ) (N : ℕ)
    (x y : ℝ × M)
    (hf : y.1 < x.1 → ContMDiffAt I 𝓘(ℝ, ℝ) 2
      (fun z => intrinsicNormalParametrix g ψ D ρ N y.1 (x.1, y.2, z)) x.2) :
    let J := I.transContinuousLinearEquiv e
    let _ : J.Boundaryless := boundaryless_modelChange e
    normalResidualKernel (fun t => modelChangeMetric e (g t)) Q ψ D ρ N x y =
      intrinsicNormalResidual g Q ψ D ρ N x y := by
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  unfold normalResidualKernel normalCausalResidual intrinsicNormalResidual
  by_cases ht : y.1 < x.1
  · simp only [ht, ite_true]
    unfold coefficientHeatOperator
    simp_rw [normalParametrix_modelChange]
    rw [modelChangeMetric_laplacian e (g x.1) (hf ht)]
  · simp only [ht, ite_false]

end HeatParametrix
