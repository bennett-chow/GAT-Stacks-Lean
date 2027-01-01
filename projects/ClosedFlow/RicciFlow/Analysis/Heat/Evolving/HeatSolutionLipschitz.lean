/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Heat.Evolving.Lipschitz
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelUniqueness

/-!
# Lipschitz preservation for actual heat solutions on the original time domain

An arbitrary finite-regularity heat solution agrees with the same supplied
kernel evolution. On a super-Ricci flow this preserves its initial metric
Lipschitz constant, including zero and both closed time endpoints.

This receives Lemma `Lem_Lipschitz_preserved`, lines385–387 of Bamler I,
arXiv:2008.07093v3, without replacing the super-Ricci inequality by a Ricci
flow equation. No assertion involves values outside the original time set.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] [PreconnectedSpace M]

/-- Every actual heat solution preserves its initial nonnegative metric
Lipschitz constant on an admitted original super-Ricci window. Equality of
the two times uses the initial value directly; no kernel diagonal is assumed. -/
theorem IsHeatSolution.lipschitz_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    {s t : ℝ} {φ : M → ℝ} {u : ℝ → M → ℝ} {L : ℝ≥0}
    (hu : IsHeatSolution g s t φ u)
    (hK : IsEvolvingHeatKernelOn g J K)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hst : s ≤ t) (hwindow : Icc s t ⊆ J)
    (hφ : ∀ x y, edist (φ x) (φ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf (g s) x y)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
    (x y : M) :
    edist (u t x) (u t y) ≤ (L : ℝ≥0∞) * riemannianEDistOf (g t) x y := by
  rcases hst.eq_or_lt with he | hst
  · subst t
    simpa only [hu.initial] using hφ x y
  have hKst := hK s t hst hwindow
  have hφc := continuous_of_riemannianEDistOf_lipschitz (g s) hφ
  have he := hu.unique (hKst.solvesContinuousData s ⟨le_rfl, hst⟩ φ hφc)
  rw [he t ⟨hst.le, le_rfl⟩ x, he t ⟨hst.le, le_rfl⟩ y]
  exact kernelEvolution_lipschitz hKst
    (metricFamilyLocallySmoothOn_of_locallySmoothOn hg hwindow)
    le_rfl hst.le le_rfl φ hφ hSR x y

/-- The real-distance form of original-domain Lipschitz preservation for
an arbitrary actual heat solution, with the identical initial constant. -/
theorem IsHeatSolution.abs_sub_le_of_lipschitz_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    {s t : ℝ} {φ : M → ℝ} {u : ℝ → M → ℝ} {L : ℝ≥0}
    (hu : IsHeatSolution g s t φ u)
    (hK : IsEvolvingHeatKernelOn g J K)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hst : s ≤ t) (hwindow : Icc s t ⊆ J)
    (hφ : ∀ x y, edist (φ x) (φ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf (g s) x y)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
    (x y : M) :
    |u t x - u t y| ≤ (L : ℝ) * (riemannianEDistOf (g t) x y).toReal := by
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (riemannianEDistOf_ne_top (g t) x y))
    (hu.lipschitz_on hK hg hst hwindow hφ hSR x y)
  simpa only [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_mul, ENNReal.coe_toReal] using hh

end RicciFlow.Analysis.Heat.Evolving
