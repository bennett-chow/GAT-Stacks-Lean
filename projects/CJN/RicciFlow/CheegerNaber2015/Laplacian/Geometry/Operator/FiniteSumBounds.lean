/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.PoissonComposition
import DifferentialGeometry.Geometry.Operator.LaplacianLinearity

/-! Pointwise gradient and Laplacian bounds for genuine finite smooth sums. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The squared gradient of a finite smooth sum is bounded by cardinality squared
 times a common squared-gradient bound. -/
theorem normGradSq_finset_sum_le {ι : Type*}
    (g : SmoothRiemannianMetric I M) (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i ∈ s, ContMDiff I 𝓘(ℝ) ∞ (f i)) (x : M) {G : ℝ}
    (hG : ∀ i ∈ s, normGradSqFun g (f i) x ≤ G) :
    normGradSqFun g (fun y => ∑ i ∈ s, f i y) x ≤ (s.card : ℝ) ^ 2 * G := by
  have hgrad : gradFun g (fun y => ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, gradFun g (f i) x := by
    rw [show (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, f i from by
      ext y
      simp only [Finset.sum_apply]]
    simpa only [gradient_eq_gradFun] using
      gradientFun_sum g s (x := x) (fun i hi => (hf i hi).mdifferentiableAt (by simp))
  have hcross (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      g.inner x (gradFun g (f i) x) (gradFun g (f j) x) ≤ G := by
    have hh := metric_inner_self_nonneg g x (gradFun g (f i) x - gradFun g (f j) x)
    simp only [map_sub, sub_apply] at hh
    rw [g.symm x (gradFun g (f j) x) (gradFun g (f i) x)] at hh
    have hiG := hG i hi
    have hjG := hG j hj
    simp only [normGradSqFun_def] at hiG hjG
    linarith
  rw [normGradSqFun_def, hgrad]
  simp only [map_sum, sum_apply]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, G := Finset.sum_le_sum fun i hi =>
      Finset.sum_le_sum fun j hj => hcross j hj i hi
    _ = (s.card : ℝ) ^ 2 * G := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

/-- The absolute Laplacian of a finite smooth sum is bounded by its cardinality
 times a common absolute-Laplacian bound. -/
theorem abs_laplacian_finset_sum_le {ι : Type*}
    (g : SmoothRiemannianMetric I M) (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i ∈ s, ContMDiff I 𝓘(ℝ) ∞ (f i)) (x : M) {D : ℝ}
    (hD : ∀ i ∈ s, |laplacian (LeviCivita g) g (f i) x| ≤ D) :
    |laplacian (LeviCivita g) g (fun y => ∑ i ∈ s, f i y) x| ≤ (s.card : ℝ) * D := by
  rw [laplacian_finset_sum_at (LeviCivita g) g s
    (fun i hi => Eventually.of_forall ((hf i hi).mdifferentiable (by simp)))
    (fun i hi => (gradientFun_contMDiffAt g (hf i hi).contMDiffAt).mdifferentiableAt (by simp))]
  exact (Finset.abs_sum_le_sum_abs ..).trans (by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hD)
end DifferentialGeometry
