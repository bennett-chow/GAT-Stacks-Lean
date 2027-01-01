/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.CompleteDistanceTimeSupport

/-! # Distance supports under either time orientation -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open Manifold (riemannianEDist)
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

/-- A differentiable time change of speed at most one preserves the absolute
time bound of the actual distance support. This includes time reversal. -/
theorem distance_upper_support_under_time_change
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (τ : ℝ → ℝ) {t K : ℝ}
    (hτ : DifferentiableAt ℝ τ t) (hspeed : |deriv τ t| ≤ 1)
    (ht : τ t ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric (τ t)))
    (hn : 2 ≤ Module.finrank ℝ E) (hK : 0 ≤ K)
    (hRic : ∀ y : M, ∀ v : TangentSpace I y,
      |ricciTensor (I := I) (S.base.metric (τ t)) y v v| ≤
        K * (S.base.metric (τ t)).inner y v v)
    (O x : M) (hx : 0 < (riemannianEDistOf (I := I) (S.base.metric (τ t)) O x).toReal) :
    ∃ ρ : ℝ → M → ℝ,
      ρ t x = (riemannianEDistOf (I := I) (S.base.metric (τ t)) O x).toReal ∧
      (∀ᶠ y in 𝓝 x, ∀ s : ℝ,
        riemannianEDistOf (I := I) (S.base.metric (τ s)) O y ≤ ENNReal.ofReal (ρ s y)) ∧
      DifferentiableAt ℝ (fun s => ρ s x) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric (τ t)) (ρ t) y) x ∧
      (S.base.metric (τ t)).inner x (gradientFun (I := I) (S.base.metric (τ t)) (ρ t) x)
        (gradientFun (I := I) (S.base.metric (τ t)) (ρ t) x) = 1 ∧
      laplacian (LeviCivita (S.base.metric (τ t))) (S.base.metric (τ t)) (ρ t) x ≤
        2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) /
          (riemannianEDistOf (I := I) (S.base.metric (τ t)) O x).toReal +
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.sqrt K ∧
      |deriv (fun s => ρ s x) t| ≤
        K * (riemannianEDistOf (I := I) (S.base.metric (τ t)) O x).toReal := by
  obtain ⟨ρ, heq, hupper, htime, hspace, hgrad, hnorm, hlap, habs⟩ :=
    exists_distance_upper_support_with_time_bound S hS ht hcomplete hn hK hRic O x hx
  refine ⟨fun s y => ρ (τ s) y, heq, ?_, htime.comp t hτ, hspace, hgrad, hnorm, hlap, ?_⟩
  · filter_upwards [hupper] with y hy s
    exact hy (τ s)
  · have hd := (htime.hasDerivAt.comp t hτ.hasDerivAt).deriv
    dsimp only [Function.comp_def] at hd ⊢
    rw [hd, abs_mul]
    exact (mul_le_mul_of_nonneg_left hspeed (abs_nonneg _)).trans
      (by simpa only [mul_one] using habs)

end RicciFlow.Geometry.Flow
