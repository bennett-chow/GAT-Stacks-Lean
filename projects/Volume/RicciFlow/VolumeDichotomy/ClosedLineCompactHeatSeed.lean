/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # Compact heat seeds in the prescribed strong-line comparison charts

Extend a compact smooth seed to the whole closed row through its assigned
embedding. Uniform metric comparison controls its actual initial gradient
energy in every probability measure, including the distinguished pole row.
-/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [IsManifold 𝓘(ℝ, F) ∞ N] in
/-- An injective local diffeomorphism transports a compact smooth test by
its inverse on the open image and by zero on the complement. -/
theorem closedLine_compact_chart_seed_smooth
    (e : M → N) (he : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e) (hin : Injective e)
    {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) (hC : HasCompactSupport φ) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (e.extend φ 0) := by
  intro z
  by_cases hz : z ∈ range e
  · obtain ⟨x, rfl⟩ := hz
    let a := (he x).localInverse
    have hs := hφ.contMDiffAt.comp (e x) (he x).contMDiffAt_localInverse
    apply hs.congr_of_eventuallyEq
    filter_upwards [(he x).localInverse_eventuallyEq_right] with y hy
    change e (a y) = y at hy
    change e.extend φ 0 y = φ (a y)
    exact (congrArg (e.extend φ 0) hy).symm.trans (hin.extend_apply φ 0 (a y))
  · have hout : z ∉ tsupport (e.extend φ 0) := by
      rw [hC.tsupport_extend_zero he.contMDiff.continuous hin]
      exact fun hh => hz (image_subset_range _ _ hh)
    exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hout)

/-- The gradient-energy hypothesis for commuting the original heat kernels
is available uniformly for all smooth compact chart seeds individually.
The bound comes from the fixed seed and its limiting metric. -/
theorem closedLine_compact_chart_seed_initial_energy
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (e : ℕ → M → N) (he : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (e i))
    (hin : ∀ i, Injective (e i))
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i) (e i) (he i)) g g)
    {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) (hC : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ μ : Measure N, IsProbabilityMeasure μ →
      (∫ z, normGradSqFun (G i) ((e i).extend φ 0) z ∂μ) ≤ C := by
  classical
  let m (i : ℕ) := localPullMetric (G i) (e i) (he i)
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (normGradSqFun_continuous g hφ).continuousOn
  let C := 2 * max 0 B
  have hC₀ : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, ?_⟩
  filter_upwards [hg.eventually_quadratic_bounds hC (show (0 : ℝ) < 1 / 2 by norm_num)]
    with i hi μ hμ
  let : IsProbabilityMeasure μ := hμ
  let ψ := (e i).extend φ 0
  have hs := closedLine_compact_chart_seed_smooth (e i) (he i) (hin i) hφ hC
  have hbound (z : N) : normGradSqFun (G i) ψ z ≤ C := by
    by_cases hz : z ∈ tsupport ψ
    · rw [show tsupport ψ = e i '' tsupport φ from
        hC.tsupport_extend_zero (he i).contMDiff.continuous (hin i)] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      rw [← normGradSqFun_localPull (G i) (e i) (he i) ψ x (hs.mdifferentiableAt (by simp)),
        show ψ ∘ e i = φ from funext ((hin i).extend_apply φ 0)]
      let v := gradFun (m i) φ x
      let u := gradFun g φ x
      have eq : (m i).inner x v v = g.inner x u v :=
        (inner_gradFun (m i) φ x v).trans (inner_gradFun g φ x v).symm
      have hlow := (hi x hx v).1
      change (1 - 1 / 2) * g.inner x v v ≤ (m i).inner x v v at hlow
      have hnon := metric_inner_self_nonneg g x (v - (2 : ℝ) • u)
      simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, g.symm x v u] at hnon
      have hmax := hB x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (normGradSqFun_nonneg _ _ _)] at hmax
      change g.inner x u u ≤ B at hmax
      change (m i).inner x v v ≤ 2 * max 0 B
      linarith only [hnon, hlow, eq, hmax, le_max_right 0 B]
    · have hder := (notMem_tsupport_iff_eventuallyEq.mp hz).mfderiv_eq (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ))
      have hzero : mfderiv 𝓘(ℝ, F) 𝓘(ℝ) ψ z = 0 := by
        simpa only [Pi.zero_def, mfderiv_const, ContinuousLinearMap.comp_zero] using hder
      rw [normGradSqFun_def, gradFun_eq_zero_of_mfderiv_eq_zero _ _ hzero]
      simpa using hC₀
  have hnorm (z : N) : ‖normGradSqFun (G i) ψ z‖ ≤ C := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (normGradSqFun_nonneg _ _ _)] using hbound z
  have H := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hnorm)
  apply (le_abs_self _).trans
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using H

end RicciFlow.VolumeDichotomy
