/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGram
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExteriorNorm
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.LinearAlgebra.ExteriorShear

/-! Actual scalar coordinate shears induce the canonical gradient and exterior shear. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Finset
open Geometry.Operator Geometry.Connection
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Subtracting a constant first-coordinate combination acts on actual gradients
by the corresponding shear; differentiability is required only at the point. -/
theorem gradFun_sub_sum_coordinates
    (g : SmoothRiemannianMetric I M) {n : ℕ} (u : Fin n → M → ℝ)
    (f : M → ℝ) (c : Fin n → ℝ) {x : M}
    (hu : ∀ a, MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    gradFun g (fun y => f y - ∑ a, c a * u a y) x =
      gradFun g f x - ∑ a, c a • gradFun g (u a) x := by
  have hsum : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => ∑ a, c a * u a y) x := by
    have he : (fun y => ∑ a, c a * u a y) = ∑ a, c a • u a := by
      funext y
      simp
    rw [he]
    exact MDifferentiableAt.sum (t := Finset.univ) fun a _ => (hu a).const_smul (c a)
  rw [gradFun_sub g hf hsum]
  congr 1
  exact gradFun_matrix_rows g (fun (_ : Fin 1) a => c a) u hu 0

/-- The actual gradient exterior product is preserved by this original scalar
coordinate shear. This identity also covers no preceding coordinates. -/
theorem exterior_gradient_sub_sum_coordinates
    (g : SmoothRiemannianMetric I M) {n : ℕ} (u : Fin n → M → ℝ)
    (f : M → ℝ) (c : Fin n → ℝ) {x : M}
    (hu : ∀ a, MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    exteriorPower.ιMulti ℝ (n + 1)
      (Fin.cons (gradFun g (fun y => f y - ∑ a, c a * u a y) x)
        (fun a => gradFun g (u a) x)) =
      exteriorPower.ιMulti ℝ (n + 1)
        (Fin.cons (gradFun g f x) (fun a => gradFun g (u a) x)) := by
  rw [gradFun_sub_sum_coordinates g u f c hu hf]
  exact exteriorPower.ιMulti_cons_sub_sum_smul _ _ _
end DifferentialGeometry
