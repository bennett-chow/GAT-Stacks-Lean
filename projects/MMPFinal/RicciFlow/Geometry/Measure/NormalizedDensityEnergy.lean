/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.DirectionalEnergy
import RicciFlow.Geometry.Operator.WeightedDivergenceSmooth

/-!
# Squared weighted divergence from density energy

Bounded fields convert the actual normalized density energy into squared
drift control. Adding unweighted divergence energy gives weighted
divergence energy; divergence-free fields need only the density term.
No finite-volume or probability assumption is imposed.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
/-- A bounded field turns normalized density energy into squared weighted drift control. -/
theorem integrable_normalizedDensityDerivative_sq_of_energy
    (g : SmoothRiemannianMetric I M) (μ : Measure M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hm0 : ∀ x, m x ≠ 0)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {A : ℝ} (hV : ∀ x, g.inner x (V x) (V x) ≤ A ^ 2)
    (hmE : Integrable (fun x => g.inner x (gradientFun g m x) (gradientFun g m x) /
      (m x) ^ 2) μ) :
    Integrable (fun x => (mvfderiv I m x (V x) / m x) ^ 2) μ ∧
      (∫ x, (mvfderiv I m x (V x) / m x) ^ 2 ∂μ) ≤
        A ^ 2 * (∫ x, g.inner x (gradientFun g m x) (gradientFun g m x) / (m x) ^ 2 ∂μ) := by
  let mb : C^∞⟮I, M; ℝ⟯ := ⟨m, hm⟩
  have hb (x : M) : (mvfderiv I m x (V x) / m x) ^ 2 ≤
      A ^ 2 * (g.inner x (gradientFun g m x) (gradientFun g m x) / (m x) ^ 2) := by
    rw [div_pow]
    have h := div_le_div_of_nonneg_right
      (directionalDerivative_sq_le_energy g mb x (V x) (hV x)) (sq_nonneg (m x))
    simpa only [mb, ContMDiffMap.coeFn_mk, mul_div_assoc] using h
  have hd := hmE.const_mul (A ^ 2)
  have hs := (((contMDiff_directionalDerivative hm V).div₀ hm hm0).pow 2).continuous
  have hi : Integrable (fun x => (mvfderiv I m x (V x) / m x) ^ 2) μ := by
    apply hd.mono' hs.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, Pi.div_apply, abs_sq] using hb x
  refine ⟨hi, (integral_mono hi hd hb).trans_eq ?_⟩
  exact integral_const_mul _ _

/-- A divergence-free field has weighted divergence energy controlled by density energy alone. -/
theorem integrable_weightedDivergence_sq_of_divergence_zero
    (g : SmoothRiemannianMetric I M) (μ : Measure M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hm0 : ∀ x, m x ≠ 0)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {A : ℝ} (hV : ∀ x, g.inner x (V x) (V x) ≤ A ^ 2)
    (hdiv : ∀ x, divergence (LeviCivita g) V x = 0)
    (hmE : Integrable (fun x => g.inner x (gradientFun g m x) (gradientFun g m x) /
      (m x) ^ 2) μ) :
    Integrable (fun x => (weightedDivergence g m V x) ^ 2) μ ∧
      (∫ x, (weightedDivergence g m V x) ^ 2 ∂μ) ≤
        A ^ 2 * (∫ x, g.inner x (gradientFun g m x) (gradientFun g m x) / (m x) ^ 2 ∂μ) := by
  simpa only [weightedDivergence, hdiv, zero_add] using
    integrable_normalizedDensityDerivative_sq_of_energy g μ hm hm0 V hV hmE

variable [I.Boundaryless] [T2Space M]
/-- Finite divergence and density energies control the actual weighted divergence energy. -/
theorem integrable_weightedDivergence_sq_of_energy
    (g : SmoothRiemannianMetric I M) (μ : Measure M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hm0 : ∀ x, m x ≠ 0)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {A : ℝ} (hV : ∀ x, g.inner x (V x) (V x) ≤ A ^ 2)
    (hdiv : Integrable (fun x => (divergence (LeviCivita g) V x) ^ 2) μ)
    (hmE : Integrable (fun x => g.inner x (gradientFun g m x) (gradientFun g m x) /
      (m x) ^ 2) μ) :
    Integrable (fun x => (weightedDivergence g m V x) ^ 2) μ ∧
      (∫ x, (weightedDivergence g m V x) ^ 2 ∂μ) ≤
        2 * (∫ x, (divergence (LeviCivita g) V x) ^ 2 ∂μ) +
        2 * A ^ 2 * (∫ x, g.inner x (gradientFun g m x) (gradientFun g m x) / (m x) ^ 2 ∂μ) := by
  have hρ := integrable_normalizedDensityDerivative_sq_of_energy g μ hm hm0 V hV hmE
  let R : M → ℝ := fun x => 2 * ((divergence (LeviCivita g) V x) ^ 2 +
    (mvfderiv I m x (V x) / m x) ^ 2)
  have hR : Integrable R μ := (hdiv.add hρ.1).const_mul 2
  have hb (x : M) : (weightedDivergence g m V x) ^ 2 ≤ R x := by
    dsimp only [weightedDivergence, R]
    nlinarith [sq_nonneg (divergence (LeviCivita g) V x - mvfderiv I m x (V x) / m x)]
  have hi : Integrable (fun x => (weightedDivergence g m V x) ^ 2) μ := by
    apply hR.mono'
      ((contMDiff_weightedDivergence g hm hm0 V).pow 2).continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_sq] using hb x
  refine ⟨hi, (integral_mono hi hR hb).trans ?_⟩
  dsimp only [R]
  rw [integral_const_mul, integral_add hdiv hρ.1]
  nlinarith [hρ.2]
end DifferentialGeometry.Geometry.Operator
