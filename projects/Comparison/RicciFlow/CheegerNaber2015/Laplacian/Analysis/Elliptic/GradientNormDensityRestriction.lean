/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalWeightedHessian
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative

/-! The zero-extended scalar Bochner quotient respects the original open domain. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The actual scalar Bochner quotient, zero extended at critical points,
is unchanged by canonical restriction to the original open smooth domain. -/
theorem gradient_norm_laplacian_density_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) (x : U) :
    let gU := g.restrictOpen U
    let f := fun y : U => u (y : M)
    let qU := fun y => Real.sqrt (normGradSqFun gU f y)
    let q := fun y => Real.sqrt (normGradSqFun g u y)
    (normSq0S gU x 2 (hessTensorAt gU f x) +
      ricciTensor gU x (gradFun gU f x) (gradFun gU f x) - normGradSqFun gU qU x) / qU x =
      (normSq0S g (x : M) 2 (hessTensorAt g u (x : M)) +
        ricciTensor g (x : M) (gradFun g u (x : M)) (gradFun g u (x : M)) -
          normGradSqFun g q (x : M)) / q (x : M) := by
  let gU := g.restrictOpen U
  let f := fun y : U => u (y : M)
  let qU := fun y => Real.sqrt (normGradSqFun gU f y)
  let q := fun y => Real.sqrt (normGradSqFun g u y)
  have hgrad (y : U) : normGradSqFun gU f y = normGradSqFun g u (y : M) :=
    normGradSqFun_restrictOpen_of_mdifferentiableAt g U y
      ((hu.contMDiffAt (U.isOpen.mem_nhds y.property)).mdifferentiableAt (by simp))
  have hq : qU = fun y : U => q (y : M) := by funext y; simp only [qU, hgrad, q]
  change (_ - normGradSqFun gU qU x) / qU x = (_ - normGradSqFun g q (x : M)) / q (x : M)
  rw [hq]
  by_cases hp : 0 < normGradSqFun g u (x : M)
  · have he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (normGradSqFun g u) U :=
      contMDiffOn_inner_gradFun g U.isOpen hu hu
    have hqs : MDifferentiableAt I 𝓘(ℝ, ℝ) q (x : M) :=
      ((Real.contDiffAt_sqrt hp.ne').contMDiffAt.comp (x : M)
        (he.contMDiffAt (U.isOpen.mem_nhds x.property))).mdifferentiableAt (by simp)
    rw [normGradSqFun_restrictOpen_of_mdifferentiableAt g U x hqs,
      normSq_hessTensorAt_restrictOpen_of_contMDiffOn g U hu]
    have hg := gradFun_restrictOpen g U u x
      ((hu.contMDiffAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt (by simp))
    rw [mfderiv_subtype_val_apply] at hg
    change gradFun gU f x = gradFun g u (x : M) at hg
    rw [ricciTensor_restrictOpen, mfderiv_subtype_val_apply, hg]
  · have hz : q (x : M) = 0 := by
      dsimp only [q]
      rw [le_antisymm (not_lt.mp hp) (normGradSqFun_nonneg g u (x : M)), Real.sqrt_zero]
    simp only [hz, div_zero]

end DifferentialGeometry
