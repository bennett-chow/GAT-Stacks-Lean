/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.CapacityIntegrationByParts
import RicciFlow.Geometry.Operator.ScalarComposition
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Complex weighted integration by parts under capacity cutoffs

The real theorem applies to the real and imaginary components of a bounded
smooth complex test. The actual complex directional derivative is assumed
integrable and identifies both component derivatives by the linear chain rule.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩



/-- Capacity cutoffs justify integration by parts for bounded smooth complex tests. -/
theorem integral_complex_directionalDerivative_eq_neg_of_capacity
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    [IsProbabilityMeasure ((riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x)))]
    (hlim : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (m x)),
      Tendsto (fun j => χ j x) atTop (𝓝 1))
    (he : ∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (he0 : Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)))
      atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hv : ∀ x, g.inner x (v x) (v x) ≤ C ^ 2)
    (hdiv : Integrable (weightedDivergence g m v)
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) {W : ℝ} (hW : 0 ≤ W) (hφW : ∀ x, ‖φ x‖ ≤ W)
    (hdφ : Integrable (fun x => mvfderiv I φ x (v x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)))) :
    (∫ x, mvfderiv I φ x (v x)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) =
    -(∫ x, φ x * (weightedDivergence g m v x : ℂ)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) := by
  let μ := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  let φre : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => (φ x).re, Complex.reCLM.contDiff.contMDiff.comp φ.contMDiff⟩
  let φim : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => (φ x).im, Complex.imCLM.contDiff.contMDiff.comp φ.contMDiff⟩
  have hre (x : M) : mvfderiv I φre x (v x) = (mvfderiv I φ x (v x)).re :=
    mvfderiv_clm_comp_apply Complex.reCLM
      (φ.contMDiff.mdifferentiable (by simp) x) (v x)
  have him (x : M) : mvfderiv I φim x (v x) = (mvfderiv I φ x (v x)).im :=
    mvfderiv_clm_comp_apply Complex.imCLM
      (φ.contMDiff.mdifferentiable (by simp) x) (v x)
  have hdirre : Integrable (fun x => mvfderiv I φre x (v x)) μ := by
    simp_rw [hre]
    simpa only [RCLike.re_to_complex] using hdφ.re
  have hdirim : Integrable (fun x => mvfderiv I φim x (v x)) μ := by
    simp_rw [him]
    simpa only [RCLike.im_to_complex] using hdφ.im
  have hgr := integral_directionalDerivative_eq_neg_of_capacity
    g hm hmpos v χ hχc hχ0 hχ1 hlim he he0 hC hv hdiv φre hW
    (fun x => (Complex.abs_re_le_norm (φ x)).trans (hφW x)) hdirre
  have hgi := integral_directionalDerivative_eq_neg_of_capacity
    g hm hmpos v χ hχc hχ0 hχ1 hlim he he0 hC hv hdiv φim hW
    (fun x => (Complex.abs_im_le_norm (φ x)).trans (hφW x)) hdirim
  simp_rw [hre] at hgr
  simp_rw [him] at hgi
  have hp : Integrable (fun x => φ x * (weightedDivergence g m v x : ℂ)) μ :=
    hdiv.ofReal.bdd_mul φ.contMDiff.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall hφW)
  apply Complex.ext
  · change RCLike.re (∫ x, mvfderiv I φ x (v x) ∂μ) =
      -RCLike.re (∫ x, φ x * (weightedDivergence g m v x : ℂ) ∂μ)
    rw [← integral_re hdφ, ← integral_re hp]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    convert hgr using 1
  · change RCLike.im (∫ x, mvfderiv I φ x (v x) ∂μ) =
      -RCLike.im (∫ x, φ x * (weightedDivergence g m v x : ℂ) ∂μ)
    rw [← integral_im hdφ, ← integral_im hp]
    simp only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add]
    convert hgi using 1
end DifferentialGeometry.Integral.Measure
