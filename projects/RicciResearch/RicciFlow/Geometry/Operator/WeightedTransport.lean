/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.PositiveWeightedLaplacian

/-!
# Energy minimization for an actual weighted Poisson solution

The metric and weighted measure are the geometric ones. The smooth solution
of the Poisson equation is explicit input to this variational theorem; its
existence is a separate elliptic result. Competitors need only finite energy
and integrable pairings satisfying the weak continuity equation.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smooth solution gradient satisfies the finite-energy weak continuity equation. -/
theorem weightedPoisson_gradient_admissible (g : SmoothRiemannianMetric I M)
    (f φ : C^∞⟮I, M; ℝ⟯) (q : M → ℝ)
    (hφ : ∀ y, positiveWeightedLaplacian g f φ y = q y)
    (h : C^∞⟮I, M; ℝ⟯) :
    Integrable (fun y => g.inner y (gradFun g h y) (gradFun g φ y)) (weightedVolume g f) ∧
    (∫ y, g.inner y (gradFun g h y) (gradFun g φ y) ∂weightedVolume g f) =
      ∫ y, h y * q y ∂weightedVolume g f := by
  have hc := DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner
    g (gradG g h) (gradG g φ)
  have hcont : Continuous (fun y => g.inner y (gradFun g h y) (gradFun g φ y)) := by
    simpa only [grad_g_apply] using hc.continuous
  refine ⟨hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  have hg := positiveWeightedLaplacian_green g f h φ
  simp_rw [hφ] at hg
  exact hg.symm

/-- The exact orthogonal energy decomposition for any admissible finite-energy
competitor to a smooth weighted Poisson solution. -/
theorem weightedPoisson_energy_pythagoras (g : SmoothRiemannianMetric I M)
    (f φ : C^∞⟮I, M; ℝ⟯) (q : M → ℝ)
    (hφ : ∀ y, positiveWeightedLaplacian g f φ y = q y)
    (Z : ∀ y, TangentSpace I y)
    (hZZ : Integrable (fun y => g.inner y (Z y) (Z y)) (weightedVolume g f))
    (hZ : ∀ h : C^∞⟮I, M; ℝ⟯,
      Integrable (fun y => g.inner y (gradFun g h y) (Z y)) (weightedVolume g f) ∧
      (∫ y, g.inner y (gradFun g h y) (Z y) ∂weightedVolume g f) =
        ∫ y, h y * q y ∂weightedVolume g f) :
    (∫ y, g.inner y (Z y) (Z y) ∂weightedVolume g f) =
      (∫ y, g.inner y (gradFun g φ y) (gradFun g φ y) ∂weightedVolume g f) +
      ∫ y, g.inner y (Z y - gradFun g φ y) (Z y - gradFun g φ y)
        ∂weightedVolume g f := by
  have hGG : Integrable (fun y => g.inner y (gradFun g φ y) (gradFun g φ y))
      (weightedVolume g f) := by
    have hc := DifferentialGeometry.Analysis.Laplacian.continuous_inner_gradFun_self g φ
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcross : (∫ y, g.inner y (gradFun g φ y) (Z y) ∂weightedVolume g f) =
      ∫ y, g.inner y (gradFun g φ y) (gradFun g φ y) ∂weightedVolume g f := by
    have hgreen := positiveWeightedLaplacian_green g f φ φ
    simp_rw [hφ] at hgreen
    exact (hZ φ).2.trans hgreen
  have hpoint (y : M) :
      g.inner y (Z y - gradFun g φ y) (Z y - gradFun g φ y) =
        g.inner y (Z y) (Z y) - 2 * g.inner y (gradFun g φ y) (Z y) +
          g.inner y (gradFun g φ y) (gradFun g φ y) := by
    simp only [map_sub, sub_apply]
    rw [g.symm y (Z y) (gradFun g φ y)]
    ring
  simp_rw [hpoint]
  have hadd := integral_add (hZZ.sub ((hZ φ).1.const_mul 2)) hGG
  simp only [Pi.sub_apply] at hadd
  rw [hadd,
    integral_sub hZZ ((hZ φ).1.const_mul 2), integral_const_mul, hcross]
  ring

/-- The solution gradient is the unique minimizer up to equality almost everywhere.
The integrability assumptions express the finite-energy weak formulation. -/
theorem weightedPoisson_energy_minimizer (g : SmoothRiemannianMetric I M)
    (f φ : C^∞⟮I, M; ℝ⟯) (q : M → ℝ)
    (hφ : ∀ y, positiveWeightedLaplacian g f φ y = q y)
    (Z : ∀ y, TangentSpace I y)
    (hZZ : Integrable (fun y => g.inner y (Z y) (Z y)) (weightedVolume g f))
    (hZ : ∀ h : C^∞⟮I, M; ℝ⟯,
      Integrable (fun y => g.inner y (gradFun g h y) (Z y)) (weightedVolume g f) ∧
      (∫ y, g.inner y (gradFun g h y) (Z y) ∂weightedVolume g f) =
        ∫ y, h y * q y ∂weightedVolume g f) :
    (∫ y, g.inner y (gradFun g φ y) (gradFun g φ y) ∂weightedVolume g f) ≤
      (∫ y, g.inner y (Z y) (Z y) ∂weightedVolume g f) ∧
    ((∫ y, g.inner y (Z y) (Z y) ∂weightedVolume g f) =
      (∫ y, g.inner y (gradFun g φ y) (gradFun g φ y) ∂weightedVolume g f) ↔
        ∀ᵐ y ∂weightedVolume g f, Z y = gradFun g φ y) := by
  have he := weightedPoisson_energy_pythagoras g f φ q hφ Z hZZ hZ
  have hn (y : M) := metric_inner_self_nonneg g y (Z y - gradFun g φ y)
  have hGG : Integrable (fun y => g.inner y (gradFun g φ y) (gradFun g φ y))
      (weightedVolume g f) := by
    have hc := DifferentialGeometry.Analysis.Laplacian.continuous_inner_gradFun_self g φ
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable
      (fun y => g.inner y (Z y - gradFun g φ y) (Z y - gradFun g φ y))
      (weightedVolume g f) := by
    have h := (hZZ.sub ((hZ φ).1.const_mul 2)).add hGG
    apply h.congr
    filter_upwards [] with y
    simp only [Pi.add_apply, Pi.sub_apply]
    simp only [map_sub, sub_apply]
    rw [g.symm y (Z y) (gradFun g φ y)]
    ring
  have hnonneg : 0 ≤ ∫ y, g.inner y (Z y - gradFun g φ y) (Z y - gradFun g φ y)
      ∂weightedVolume g f := integral_nonneg hn
  constructor
  · linarith
  · constructor
    · intro h
      have hz : (∫ y, g.inner y (Z y - gradFun g φ y) (Z y - gradFun g φ y)
          ∂weightedVolume g f) = 0 := by linarith
      have hae := (integral_eq_zero_iff_of_nonneg hn hi).mp hz
      filter_upwards [hae] with y hy
      apply sub_eq_zero.mp
      by_contra hne
      exact (g.pos y _ hne).ne' hy
    · intro h
      apply integral_congr_ae
      filter_upwards [h] with y hy
      rw [hy]

end RicciFlow.Geometry.Operator
