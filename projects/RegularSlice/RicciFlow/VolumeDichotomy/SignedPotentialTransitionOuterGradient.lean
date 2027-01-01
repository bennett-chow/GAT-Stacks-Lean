/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPotentialTransitionMultiplier
import RicciFlow.VolumeDichotomy.ScalarTailBoundaryFlux
import RicciFlow.VolumeDichotomy.ScalarTailMoments

/-! # Vanishing Gaussian mass of the actual outer cutoff gradient -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Exact first derivative of the actual smooth exhaustion cutoff. -/
theorem scalarTailExteriorCutoff_gradient_norm (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (l : ℕ) (x : M) :
    Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x) =
      (|deriv gaussianExhaustionCutoff (f x/(l + 1 : ℕ))|/(l + 1 : ℕ)) *
        Real.sqrt (normGradSqFun g f x) := by
  let q : C^∞⟮I, M; ℝ⟯ := ⟨fun y => f y/(l + 1 : ℕ),f.contMDiff.div_const _⟩
  have h₁ := signed_gradient_composition_norm g q gaussianExhaustionCutoff
    gaussianExhaustionCutoff.contDiff x
  have h₂ := signed_gradient_composition_norm g f (fun z : ℝ => z/(l + 1 : ℕ))
    (contDiff_id.div_const _) x
  simp only [deriv_div_const,deriv_id'',one_div] at h₂
  have hn : (0:ℝ) < (l + 1 : ℕ) := by positivity
  rw [abs_of_pos (inv_pos.mpr hn)] at h₂
  change Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x) =
    |deriv gaussianExhaustionCutoff (f x/(l + 1 : ℕ))| *
      Real.sqrt (normGradSqFun g q x) at h₁
  have hq : Real.sqrt (normGradSqFun g q x) =
      ((l + 1 : ℕ):ℝ)⁻¹ * Real.sqrt (normGradSqFun g f x) := h₂
  rw [h₁,hq]
  ring

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The first Gaussian moment removes the full outer-cutoff gradient.
The actual normalized potential identity supplies |∇f|²≤f. -/
theorem scalarTailExteriorCutoff_gradient_integral_tendsto_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f)
    (hLW : LiWangMomentStatement g f) {m : ℝ} (hm : 0 < m)
    (hfloor : ∀ x, m ≤ metricScalarAt g x) {T : ℝ} (hT : 1 ≤ T) :
    (∀ l, Integrable (fun x => Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x) *
      gaussianWeight (f : M → ℝ) T x) (riemannianVolumeMeasure (I := I) (M := M) g)) ∧
    Tendsto (fun l => ∫ x,
      Real.sqrt (normGradSqFun g (scalarTailExteriorCutoff f l) x) *
        gaussianWeight (f : M → ℝ) T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) atTop (𝓝 0) := by
  have hf := normalizedGradientRicciSoliton_potential_nonneg hn
  have hgrad (x : M) : Real.sqrt (normGradSqFun g f x) ≤ 1 + f x := by
    have hh := hn.2.2 x
    change metricScalarAt g x + normGradSqFun g f x = f x at hh
    have hS := normalizedGradientRicciSoliton_scalar_nonneg hn x
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith [hf x]
    · nlinarith [hf x]
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let A := fun x => Real.sqrt (normGradSqFun g f x) * gaussianWeight (f : M → ℝ) T x
  have hAc : Continuous A := (normGradSqFun_continuous g f.contMDiff).sqrt.mul
    (gaussianSmoothWeight f T).contMDiff.continuous
  have hAi : Integrable A μ := by
    apply (integrable_potential_pow_gaussian_of_liWangMoment hn hLW hm hfloor 1 hT).mono'
      hAc.aestronglyMeasurable
    filter_upwards with x
    change |Real.sqrt (normGradSqFun g f x) * gaussianWeight (f : M → ℝ) T x| ≤ _
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (show 0 ≤ gaussianWeight (f : M → ℝ) T x from (Real.exp_pos _).le)),pow_one]
    exact mul_le_mul_of_nonneg_right (hgrad x) (Real.exp_pos _).le
  obtain ⟨C,_,_,hC,_⟩ := gaussianExhaustionCutoff_bounds
  have hp := integral_radial_profile_tendsto μ (f : M → ℝ) A
    f.contMDiff.continuous.measurable hAi (fun z => |deriv gaussianExhaustionCutoff z|)
    ((contDiff_infty_iff_deriv.mp gaussianExhaustionCutoff.contDiff).2.continuous.abs)
    (fun z => by simpa only [abs_abs] using hC z) 1
  simpa only [pow_one,mul_zero,zero_mul,scalarTailExteriorCutoff_gradient_norm,mul_assoc,A] using hp

end RicciFlow.VolumeDichotomy
