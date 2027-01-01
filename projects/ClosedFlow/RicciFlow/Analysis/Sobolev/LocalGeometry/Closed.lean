/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.LocalGeometry.ClosedRaw
import RicciFlow.Analysis.Sobolev.LocalGeometry.Absorb

/-! # Geometric closed local Sobolev with the original volume normalization -/
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Sobolev
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Geometric local Sobolev for compact chart-locally-Lipschitz signed tests on
closed manifolds. The constant depends only on the actual and effective
dimensions; Ricci is required only on the twice-radius ball. -/
theorem closed_local_sobolev
    (g : SmoothRiemannianMetric I M) (hn : 2 ≤ Module.finrank ℝ E)
    {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (d : ℕ) (hd : 2 < d) (hnd : Module.finrank ℝ E ≤ d) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hfs : Function.support f ⊆ riemannianBallOf g o r) :
    (∫ x, |f x| ^ (2 * (d : ℝ) / (d - 2)) ∂riemannianVolumeMeasure I M g) ^
        (((d : ℝ) - 2) / d) ≤
      (localSobolevConstant (Module.finrank ℝ E) d *
        Real.exp (localSobolevConstant (Module.finrank ℝ E) d * Real.sqrt κ * r) *
        r ^ 2 / ((riemannianVolumeMeasure I M g).real (riemannianBallOf g o r)) ^
          (2 / (d : ℝ))) *
        ((∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) +
          (r⁻¹) ^ 2 * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) := by
  have hh := closed_local_sobolev_raw g hn hκ hr o hRic d hd hnd hf hfs
  have hb := localSobolevConstant_bounds (Module.finrank ℝ E) d hd
  have he : 0 ≤ ∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g :=
    integral_nonneg (normGradSqFun_nonneg g f)
  have hm : 0 ≤ ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g :=
    integral_nonneg fun x => sq_nonneg (f x)
  have ha := sobolev_quadratic_mass_absorption
    (localSobolevBaseConstant_pos (Module.finrank ℝ E) d).le
    (mul_nonneg (Real.sqrt_nonneg κ) hr.le)
    (R := r ^ 2 / ((riemannianVolumeMeasure I M g).real (riemannianBallOf g o r)) ^
      (2 / (d : ℝ))) (by positivity) he
    (F := (r⁻¹) ^ 2 * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g)
    (by positivity) hb.1 hb.2
  have hs : (Real.sqrt κ * r) ^ 2 = κ * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hκ]
  rw [hs] at ha
  apply hh.trans
  convert ha using 1 <;> ring_nf

end RicciFlow.Analysis.Sobolev
