/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Operator.LaplacianLinearity
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative

/-! Actual finite scalar combinations preserve local smooth harmonicity. -/
noncomputable section
open Bundle Manifold Set Filter Finset
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Finite constant linear combinations of smooth local harmonic functions
remain smooth and harmonic on the same open domain. -/
theorem contMDiffOn_harmonic_combination
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    {U : Set M} (hU : IsOpen U) (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) U)
    (hharm : ∀ i x, x ∈ U → laplacian (LeviCivita g) g (u i) x = 0)
    (c : Fin k → ℝ) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => ∑ i, c i * u i y) U ∧
      ∀ x ∈ U, laplacian (LeviCivita g) g (fun y => ∑ i, c i * u i y) x = 0 := by
  have hc (i : Fin k) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => c i * u i y) U :=
    contMDiffOn_const.mul (hu i)
  refine ⟨contMDiffOn_finsetSum (fun i _ => hc i), ?_⟩
  intro x hx
  have hlocal (i : Fin k) : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u i) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ((hu i).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hl := laplacian_finset_sum_at (LeviCivita g) g Finset.univ
    (fun i _ => (hlocal i).mono fun y hy => mdifferentiableAt_const.mul hy)
    (fun i _ => ((gradientFun_contMDiffAt g ((hc i).contMDiffAt
      (hU.mem_nhds hx))).mdifferentiableAt (by simp)))
  simp only [Pi.mul_apply] at hl
  rw [hl]
  apply Finset.sum_eq_zero
  intro i _
  have hh := laplacian_smul_at (LeviCivita g) g (c i) (hlocal i)
    ((gradientFun_contMDiffAt g ((hu i).contMDiffAt (hU.mem_nhds hx))).mdifferentiableAt (by simp))
  simpa only [Pi.smul_apply, smul_eq_mul, hharm i x hx, mul_zero] using! hh
end DifferentialGeometry
