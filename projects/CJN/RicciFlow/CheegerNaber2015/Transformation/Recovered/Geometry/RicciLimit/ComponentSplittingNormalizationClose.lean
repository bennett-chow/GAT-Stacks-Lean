/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingRealErrors
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.GradientComparison

/-! A positive triangular normalization of a splitting is close to the identity. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory Matrix.Norms.Operator
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- If an actual splitting and a positive lower triangular normalization have
small Gram errors on the same ball, the normalization is quantitatively close
to the identity. No completeness, Ricci bound, or larger smooth buffer is needed. -/
theorem IsComponentSplittingOnBall.norm_normalization_sub_one_le
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o : M} {r ε : ℝ} (hu : IsComponentSplittingOnBall g u o r ε)
    (hsmall : (k : ℝ) * ε ≤ 1 / 2)
    {A : Matrix (Fin k) (Fin k) ℝ} (hAt : A.IsLowerTriangular)
    (hAp : ∀ a, 0 < A a a)
    (hAu : IsComponentSplittingOnBall g (fun a y => ∑ b, A a b * u b y) o r ε) :
    ‖A - 1‖ ≤
      (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) * ε := by
  let μ := riemannianVolumeMeasure I M g
  let U := riemannianBallOf g o r
  let : IsProbabilityMeasure μ[|U] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hu.mass_ne_zero hu.mass_ne_top
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hdiff : ∀ᵐ x ∂μ[|U], ∀ a, MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x :=
    ProbabilityTheory.ae_cond_of_forall_mem hU.measurableSet fun x hx a =>
      ((hu.smooth a).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hint (a b : Fin k) : Integrable
      (fun x => g.inner x (gradFun g (u a) x) (gradFun g (u b) x)) μ[|U] := by
    have hh := (hu.real_error_bounds.1 a b).1.add
      (integrable_const (if a = b then (1 : ℝ) else 0))
    simpa only [Pi.add_def, sub_add_cancel] using hh
  have hone : (1 : Matrix (Fin k) (Fin k) ℝ).IsLowerTriangular := by
    intro a b hab
    change a < b at hab
    simp [ne_of_lt hab]
  have he : (fun a y => ∑ b : Fin k,
      (1 : Matrix (Fin k) (Fin k) ℝ) a b * u b y) = u := by
    funext a y
    exact congrFun (Matrix.one_mulVec (fun b => u b y)) a
  have hh := linfty_norm_gradient_transition_sub_one_le_of_nested_errors (D := 1) (ε := ε) g u hdiff
    (Subset.rfl : U ⊆ U) hu.mass_ne_zero hu.mass_ne_top hu.mass_ne_top hu.tolerance_pos.le
    (by simpa only [one_mul] using hsmall)
    (by simp : μ U ≤ ENNReal.ofReal (1 : ℝ) * μ U)
    hint hAt hone hAp (fun _ => by simp)
    (fun a b => (hAu.real_error_bounds.1 a b).2.2)
    (by
      change ∀ a b, (∫ x, |g.inner x
        (gradFun g ((fun a y => ∑ b, (1 : Matrix (Fin k) (Fin k) ℝ) a b * u b y) a) x)
        (gradFun g ((fun a y => ∑ b, (1 : Matrix (Fin k) (Fin k) ℝ) a b * u b y) b) x) -
        (if a = b then 1 else 0)| ∂μ[|U]) ≤ ε
      rw [he]
      exact fun a b => (hu.real_error_bounds.1 a b).2.2)
  simpa only [inv_one, mul_one, one_mul] using hh
end DifferentialGeometry
