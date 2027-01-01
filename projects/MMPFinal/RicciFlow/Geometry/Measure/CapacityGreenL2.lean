/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.CapacityDivergenceL2
import RicciFlow.Geometry.Measure.DirectionalPairingEnergy
import DifferentialGeometry.Geometry.Metric.Evaluation

/-!
# Capacity Green identity and its stability for L2 fields

On the actual positive weighted Riemannian volume, capacity cutoffs give
Green's identity for an L2 field with integrable weighted divergence and
a bounded smooth potential of finite Dirichlet energy. The stability
estimate tests an L2 field error and an L1 divergence error. Completeness,
finite volume and boundedness of the vector fields are not required.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Capacity Green identity for an L2 field and a bounded finite-energy test. -/
theorem integral_directionalDerivative_eq_neg_of_capacity_l2
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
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
    (hv : Integrable (fun x => g.inner x (v x) (v x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (hdiv : Integrable (weightedDivergence g m v)
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (φ : C^∞⟮I, M; ℝ⟯) {W : ℝ} (hφW : ∀ x, |φ x| ≤ W)
    (hφ : Integrable (fun x => g.inner x (gradientFun g φ x) (gradientFun g φ x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)))) :
    (∫ x, mvfderiv I φ x (v x)
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) =
    -(∫ x, φ x * weightedDivergence g m v x
      ∂(riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))) := by
  let μ := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  have hdφ := (integrable_directionalDerivative_of_two_energies g φ v μ hφ hv).1
  have hp : Integrable (fun x => φ x * weightedDivergence g m v x) μ :=
    hdiv.bdd_mul φ.contMDiff.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hφW x)
  have hfield (x : M) :
      g.inner x (multiplySmoothVectorField φ v x) (multiplySmoothVectorField φ v x) ≤
        W ^ 2 * g.inner x (v x) (v x) := by
    rw [metric_energy_multiplySmoothVectorField]
    have hW : 0 ≤ W := (abs_nonneg (φ x)).trans (hφW x)
    have hs : (φ x) ^ 2 ≤ W ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (φ x)) hW).2 (hφW x)
    exact mul_le_mul_of_nonneg_right hs (metric_inner_self_nonneg g x (v x))
  have hf : Integrable
      (fun x => g.inner x (multiplySmoothVectorField φ v x)
        (multiplySmoothVectorField φ v x)) μ := by
    apply (hv.const_mul (W ^ 2)).mono'
      (contMDiff_metric_inner g (multiplySmoothVectorField φ v)
        (multiplySmoothVectorField φ v)).continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs,
        abs_of_nonneg (metric_inner_self_nonneg g x (multiplySmoothVectorField φ v x))]
        using hfield x
  have hid (x : M) := weightedDivergence_multiplySmoothVectorField g m φ v x
  have hfdiv : Integrable (weightedDivergence g m (multiplySmoothVectorField φ v)) μ :=
    (hp.add hdφ).congr (Filter.Eventually.of_forall fun x => (hid x).symm)
  have hz := integral_weightedDivergence_eq_zero_of_capacity_l2 g hm hmpos
    (multiplySmoothVectorField φ v) χ hχc hχ0 hχ1 hlim he he0 hf hfdiv
  simp_rw [hid] at hz
  rw [integral_add hp hdφ] at hz
  linarith
/-- A bounded finite-energy potential tests L2 field error and L1 divergence error. -/
theorem abs_integral_directionalDerivative_add_mul_le_of_capacity_l2
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    (Q v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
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
    (hv : Integrable (fun x => g.inner x (v x) (v x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (hdiv : Integrable (weightedDivergence g m v)
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (φ : C^∞⟮I, M; ℝ⟯) {W : ℝ} (hφW : ∀ x, |φ x| ≤ W)
    (hφ : Integrable (fun x => g.inner x (gradientFun g φ x) (gradientFun g φ x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    (herror : Integrable (fun x => g.inner x (Q x - v x) (Q x - v x))
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))))
    {G : M → ℝ} (hG : Integrable G
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)))) :
    let μ := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
    Integrable (fun x => mvfderiv I φ x (Q x)) μ ∧
      |(∫ x, mvfderiv I φ x (Q x) ∂μ) + (∫ x, φ x * G x ∂μ)| ≤
        Real.sqrt (∫ x, g.inner x (gradientFun g φ x) (gradientFun g φ x) ∂μ) *
          Real.sqrt (∫ x, g.inner x (Q x - v x) (Q x - v x) ∂μ) +
        W * ∫ x, |weightedDivergence g m v x - G x| ∂μ := by
  let μ := (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))
  have hr := integrable_directionalDerivative_of_two_energies g φ (Q - v) μ hφ herror
  have hvp := (integrable_directionalDerivative_of_two_energies g φ v μ hφ hv).1
  have hid (x : M) : mvfderiv I φ x (Q x) =
      mvfderiv I φ x ((Q - v) x) + mvfderiv I φ x (v x) := by
    change mvfderiv I φ x (Q x) =
      mvfderiv I φ x (Q x - v x) + mvfderiv I φ x (v x)
    simp only [map_sub, sub_add_cancel]
  have hQ : Integrable (fun x => mvfderiv I φ x (Q x)) μ :=
    (hr.1.add hvp).congr (Filter.Eventually.of_forall fun x => (hid x).symm)
  have hmeas := φ.contMDiff.continuous.measurable.aestronglyMeasurable (μ := μ)
  have hbound : ∀ᵐ x ∂μ, ‖φ x‖ ≤ W :=
    Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hφW x
  have hpd := hdiv.bdd_mul hmeas hbound
  have hpG := hG.bdd_mul hmeas hbound
  have herr := hdiv.sub hG
  have hpe := herr.bdd_mul hmeas hbound
  have hgreen := integral_directionalDerivative_eq_neg_of_capacity_l2
    g hm hmpos v χ hχc hχ0 hχ1 hlim he he0 hv hdiv φ hφW hφ
  have hEq : (∫ x, mvfderiv I φ x (Q x) ∂μ) + (∫ x, φ x * G x ∂μ) =
      (∫ x, mvfderiv I φ x ((Q - v) x) ∂μ) -
        ∫ x, φ x * (weightedDivergence g m v x - G x) ∂μ := by
    simp_rw [hid]
    rw [integral_add hr.1 hvp, hgreen]
    simp_rw [mul_sub]
    rw [integral_sub hpd hpG]
    ring
  have hpe_bound :
      |∫ x, φ x * (weightedDivergence g m v x - G x) ∂μ| ≤
        W * ∫ x, |weightedDivergence g m v x - G x| ∂μ := by
    calc
      _ ≤ ∫ x, |φ x * (weightedDivergence g m v x - G x)| ∂μ :=
        abs_integral_le_integral_abs
      _ ≤ ∫ x, W * |weightedDivergence g m v x - G x| ∂μ := by
        apply integral_mono
          (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hpe.norm)
          (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using herr.norm.const_mul W)
        intro x
        dsimp only
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hφW x) (abs_nonneg _)
      _ = _ := integral_const_mul _ _
  refine ⟨hQ, ?_⟩
  change |(∫ x, mvfderiv I φ x (Q x) ∂μ) + (∫ x, φ x * G x ∂μ)| ≤ _
  rw [hEq]
  exact (abs_sub _ _).trans (add_le_add
    (abs_integral_le_integral_abs.trans hr.2) hpe_bound)
end DifferentialGeometry.Integral.Measure
