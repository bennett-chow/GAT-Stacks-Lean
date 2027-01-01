/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.Nash.Closed.Energy
import RicciFlow.Analysis.Sobolev.Nash.Closed.Semigroup
import RicciFlow.Analysis.Sobolev.Nash.Spectral

/-! # Closed heat energy and Nash bounds with the actual geometric energy -/
noncomputable section
open DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace BigOperators
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual closed heat operator loses at most time times the original
Dirichlet energy in its pairing with a smooth test. -/
theorem closed_heat_gradient_defect (g : SmoothRiemannianMetric I M)
    (u : SmoothScalar g) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ‖smoothToLp g u‖ ^ 2 - ⟪smoothToLp g u, heatSemigroup g t (smoothToLp g u)⟫_ℝ ∧
      ‖smoothToLp g u‖ ^ 2 - ⟪smoothToLp g u, heatSemigroup g t (smoothToLp g u)⟫_ℝ ≤
        t * ∫ x, normGradSqFun g u.toFun x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  have hsum := hasSum_closed_spectral_gradient_energy g u
  have h := spectral_heat_energy_defect (resolventHilbertEigenbasisSigma g)
    (fun i => lambda_nonneg i) ht (smoothToLp g u) hsum.summable
  rw [← closed_heat_eq_spectral g t, hsum.tsum_eq] at h
  exact h

/-- A finite-time local bound on the heat pairing yields a Nash inequality with
the original canonical volume and gradient energy. The heat bound is an explicit
remaining analytic input; no global curvature assumption is imposed here. -/
theorem closed_nash_of_local_heat_pairing (g : SmoothRiemannianMetric I M)
    (u : SmoothScalar g) {B C p T : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hp : 0 < p) (hT : 0 < T)
    (hpair : ∀ t : ℝ, 0 < t → t ≤ T →
      ⟪smoothToLp g u, heatSemigroup g t (smoothToLp g u)⟫_ℝ ≤ C * t ^ (-p) * B) :
    (∫ x, u.toFun x ^ 2 ∂riemannianVolumeMeasure (I := I) (M := M) g) ^ (p + 1) ≤
      2 ^ (p + 1) * C *
        ((∫ x, normGradSqFun g u.toFun x ∂riemannianVolumeMeasure (I := I) (M := M) g) +
        (∫ x, u.toFun x ^ 2 ∂riemannianVolumeMeasure (I := I) (M := M) g) / T) ^ p * B := by
  have hnorm : ‖smoothToLp g u‖ ^ 2 =
      ∫ x, u.toFun x ^ 2 ∂riemannianVolumeMeasure (I := I) (M := M) g := by
    rw [← real_inner_self_eq_norm_sq, smoothToLp_inner_eq_integral_mul]
    simp only [pow_two]
  have hsum := hasSum_closed_spectral_gradient_energy g u
  have h := spectral_nash_of_local_heat_pairing (resolventHilbertEigenbasisSigma g)
    (fun i => lambda_nonneg i) (smoothToLp g u) hsum.summable hB hC hp hT
    (by simpa only [← closed_heat_eq_spectral g] using hpair)
  rw [hsum.tsum_eq, hnorm] at h
  exact h
end RicciFlow.Analysis.Sobolev
