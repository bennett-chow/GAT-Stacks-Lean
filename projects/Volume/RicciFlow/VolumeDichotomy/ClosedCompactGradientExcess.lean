/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import RicciFlow.VolumeDichotomy.ClosedRegularNashVariationPacking

/-! # Keeping the ordinary gradient excess small under compact exhaustion

Increasing the target slope by the amplitude times the cutoff slope absorbs
the new error pointwise. An ordinary volume bound on the whole slice is
therefore unnecessary.
-/
noncomputable section
open Set Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

/-- A cutoff whose differential is small where the seed is nonzero preserves
its integral gradient excess after the indicated increase in the target slope. -/
theorem closedSlice_gradient_excess_of_compact_cutoff
    [MeasurableSpace M] [BorelSpace M] (g : SmoothRiemannianMetric I M) (μ : Measure M)
    (f ψ : M → ℝ) (sf : ContMDiff I 𝓘(ℝ) ∞ f) (sψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (unit : ∀ x, ψ x ∈ Icc 0 1) (compact : HasCompactSupport ψ)
    (L A η : ℝ) (hA : 0 ≤ A) (hη : 0 ≤ η) (bound : ∀ x, |f x| ≤ A)
    (slope : ∀ x ∈ support f, ∀ v : TangentSpace I x,
      |mvfderiv I ψ x v| ≤ η * Real.sqrt (g.inner x v v)) :
    let F (x : M) := ψ x * f x
    let e (x : M) := max (Real.sqrt (normGradSqFun g f x) - L) 0
    let e' (x : M) := max (Real.sqrt (normGradSqFun g F x) - (L + A * η)) 0
    HasCompactSupport F ∧ (Integrable e μ → Integrable e' μ ∧ (∫ x, e' x ∂μ) ≤ ∫ x, e x ∂μ) := by
  intro F e e'
  refine ⟨compact.mul_right, fun ie => ?_⟩
  have comp (x : M) : |f x| * Real.sqrt (normGradSqFun g ψ x) ≤ A * η := by
    by_cases hz : f x = 0
    · simpa only [hz, abs_zero, zero_mul] using mul_nonneg hA hη
    have d := slope x hz (gradientFun g ψ x)
    rw [← inner_gradientFun] at d
    change |normGradSqFun g ψ x| ≤ η * Real.sqrt (normGradSqFun g ψ x) at d
    rw [abs_of_nonneg (normGradSqFun_nonneg g ψ x)] at d
    have s : Real.sqrt (normGradSqFun g ψ x) ≤ η := by
      by_cases hp : Real.sqrt (normGradSqFun g ψ x) = 0
      · simpa only [hp] using hη
      apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hp))
      calc
        _ = normGradSqFun g ψ x := Real.mul_self_sqrt (normGradSqFun_nonneg g ψ x)
        _ ≤ _ := d
    exact mul_le_mul (bound x) s (Real.sqrt_nonneg _) hA
  have le (x : M) : e' x ≤ e x := by
    apply max_le_max_right
    have tr := Riemannian.sqrt_inner_add_le g x
      (ψ x • gradientFun g f x) (f x • gradientFun g ψ x)
    rw [Riemannian.sqrt_inner_smul, Riemannian.sqrt_inner_smul, abs_of_nonneg (unit x).1] at tr
    have first := mul_le_of_le_one_left (Real.sqrt_nonneg (normGradSqFun g f x)) (unit x).2
    have second := comp x
    have total : Real.sqrt (normGradSqFun g F x) ≤ Real.sqrt (normGradSqFun g f x) + A * η := by
      change Real.sqrt (g.inner x (gradientFun g (fun y => ψ y * f y) x)
        (gradientFun g (fun y => ψ y * f y) x)) ≤ _
      rw [gradientFun_mul g (sψ.mdifferentiableAt (by simp)) (sf.mdifferentiableAt (by simp))]
      exact tr.trans (add_le_add first second)
    linarith
  have ce : Continuous e' :=
    ((normGradSqFun_contMDiff g (sψ.mul sf)).continuous.sqrt.sub continuous_const).max
      continuous_const
  have ie' : Integrable e' μ := ie.mono' ce.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _ : 0 ≤ e' x)]
    exact le x)
  exact ⟨ie', integral_mono ie' ie le⟩

end RicciFlow.VolumeDichotomy
