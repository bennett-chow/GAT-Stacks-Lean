/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.WeightedEnergySource
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.WeightedGradient

/-! # Separate weighted bracket and scalar source estimates on compact slices -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem integrate_source_bound
    (g : SmoothRiemannianMetric I M) {τ α C aH aQ aA : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hα : α ≤ 1 / 4) {F : M → ℝ} (hF : Continuous F) (haQ : 0 ≤ aQ)
    (hp : ∀ x, F x ≤ C + aH * normSq0S g x 2
      (hessTensorAt g (perelmanPotential (Module.finrank ℝ E) τ u) x) +
      aQ * (normGradSqFun g (perelmanPotential (Module.finrank ℝ E) τ u) x) ^ 2 +
      aA * normSq0S g x 2 (metricRicciAt g x)) :
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    let ρ := fun x => u x * Real.exp (α * f x)
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    (∫ x, ρ x * F x ∂μ) ≤ C * (∫ x, ρ x ∂μ) +
      (aH + 4 * ((Module.finrank ℝ E : ℝ) + 4) * aQ) *
        (∫ x, ρ x * normSq0S g x 2 (hessTensorAt g f x) ∂μ) +
      aA * ∫ x, ρ x * normSq0S g x 2 (metricRicciAt g x) ∂μ := by
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  let ρ := fun x => u x * Real.exp (α * f x)
  let q := normGradSqFun g f
  let Hsq := fun x => normSq0S g x 2 (hessTensorAt g f x)
  let Asq := fun x => normSq0S g x 2 (metricRicciAt g x)
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hτ hu hpos
  have hq : Continuous q := (normGradSqFun_contMDiff g hf).continuous
  have hH : Continuous Hsq := (normSq_hessTensorAt_contMDiff g hf).continuous
  have hA : Continuous Asq := by
    simpa only [metricRicci_apply] using
      (Tensor.RSTensor.normSq0S_smooth g (metricRicci g)).continuous
  have hρ : Continuous ρ := hu.continuous.mul
    (Real.continuous_exp.comp (continuous_const.mul hf.continuous))
  have hρpos (x : M) : 0 ≤ ρ x := (mul_pos (hpos x) (Real.exp_pos _)).le
  have hi {v : M → ℝ} (hc : Continuous v) : Integrable v μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i0 := (hi hρ).const_mul C
  have iH := (hi (hρ.mul hH)).const_mul aH
  have iQ := (hi (hρ.mul (hq.pow 2))).const_mul aQ
  have iA := (hi (hρ.mul hA)).const_mul aA
  have hpoint (x : M) : ρ x * F x ≤ C * ρ x + aH * (ρ x * Hsq x) +
      aQ * (ρ x * (q x) ^ 2) + aA * (ρ x * Asq x) := by
    have hh := mul_le_mul_of_nonneg_left (hp x) (hρpos x)
    change ρ x * F x ≤ ρ x * (C + aH * Hsq x + aQ * (q x) ^ 2 + aA * Asq x) at hh
    nlinarith only [hh]
  have hint := integral_mono (hi (hρ.mul hF)) (((i0.add iH).add iQ).add iA) hpoint
  erw [integral_add ((i0.add iH).add iQ) iA, integral_add (i0.add iH) iQ,
    integral_add i0 iH] at hint
  simp only [integral_const_mul, Pi.mul_apply, Pi.pow_apply] at hint
  have hQ := mul_le_mul_of_nonneg_left
    (integral_density_exp_gradient_four_le_hessian g (Module.finrank ℝ E) hτ hu hpos hα) haQ
  change aQ * (∫ x, ρ x * (q x) ^ 2 ∂μ) ≤
    aQ * (4 * ((Module.finrank ℝ E : ℝ) + 4) * ∫ x, ρ x * Hsq x ∂μ) at hQ
  change (∫ x, ρ x * F x ∂μ) ≤ C * (∫ x, ρ x ∂μ) +
    (aH + 4 * ((Module.finrank ℝ E : ℝ) + 4) * aQ) * (∫ x, ρ x * Hsq x ∂μ) +
      aA * ∫ x, ρ x * Asq x ∂μ
  nlinarith only [hint, hQ]

/-- The separate weighted bracket source is controlled by the Hessian/Ricci
squares and mass, without the smaller absorption threshold. -/
theorem integral_density_exp_bracket_source_le
    (g : SmoothRiemannianMetric I M) {τ α B : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hα : α ∈ Icc (0 : ℝ) (1 / 4)) (hB : 0 ≤ B)
    (hflower : ∀ x, -B ≤ perelmanPotential (Module.finrank ℝ E) τ u x)
    (hv : ∀ x, perelmanDifferentialBracket g τ
      (perelmanPotential (Module.finrank ℝ E) τ u) x ≤ 0) :
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    let n : ℝ := Module.finrank ℝ E
    let w := perelmanDifferentialBracket g τ f
    let q := normGradSqFun g f
    let D := fun x => normSq0S g x 2 (metricRicciAt g x + hessTensorAt g f x -
      (1 / (2 * τ)) • metricTensor0S g x)
    let ρ := fun x => u x * Real.exp (α * f x)
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    (∫ x, ρ x * -((α * (-w x / τ + f x / τ - n / (2 * τ)) - α ^ 2 * q x) * w x +
      2 * τ * D x) ∂μ) ≤
      (α * (8 * B ^ 2 + 40 * n ^ 2) / τ) * (∫ x, ρ x ∂μ) +
      (320 * (n + 2) * α * τ) * (∫ x, ρ x * normSq0S g x 2 (hessTensorAt g f x) ∂μ) +
      (40 * n * α * τ) * ∫ x, ρ x * normSq0S g x 2 (metricRicciAt g x) ∂μ := by
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  let w := perelmanDifferentialBracket g τ f
  let q := normGradSqFun g f
  let D := fun x => normSq0S g x 2 (metricRicciAt g x + hessTensorAt g f x -
    (1 / (2 * τ)) • metricTensor0S g x)
  let F := fun x => -((α * (-w x / τ + f x / τ - (Module.finrank ℝ E : ℝ) / (2 * τ)) -
    α ^ 2 * q x) * w x + 2 * τ * D x)
  have ha : 0 ≤ α := hα.1
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hτ hu hpos
  have hfc : Continuous f := hf.continuous
  have hw : Continuous w := (perelmanDifferentialBracket_contMDiff g τ hf).continuous
  have hq : Continuous q := (normGradSqFun_contMDiff g hf).continuous
  have hD : Continuous D := (normSq_ricciHessian_shift_contMDiff g hf (1 / (2 * τ))).continuous
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hh := integrate_source_bound g hτ hu hpos hα.2 hF
    (show 0 ≤ 40 * α * τ by positivity)
    (fun x => weighted_bracket_source_le g hf hτ hα.1 hB x (hflower x) (hv x))
  dsimp only at hh ⊢
  convert hh using 1
  ring

/-- The separate weighted scalar source is controlled without any lower
potential bound or differential Harnack hypothesis. -/
theorem integral_density_exp_scalar_source_le
    (g : SmoothRiemannianMetric I M) {τ α : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hα : α ∈ Icc (0 : ℝ) (1 / 4)) :
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    let n : ℝ := Module.finrank ℝ E
    let q := normGradSqFun g f
    let R := metricScalarAt g
    let Asq := fun x => normSq0S g x 2 (metricRicciAt g x)
    let ρ := fun x => u x * Real.exp (α * f x)
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    (∫ x, ρ x * -((α * n / 2 - 1) * R x + 2 * τ * Asq x - α * τ * (R x) ^ 2 +
      (α ^ 2 - α) * τ * R x * q x) ∂μ) ≤
      ((n / 2 + α * n ^ 2 / 8) / τ) * (∫ x, ρ x ∂μ) +
      (2 * (n + 4) * α * τ) * (∫ x, ρ x * normSq0S g x 2 (hessTensorAt g f x) ∂μ) +
      (2 * n * α * τ) * ∫ x, ρ x * Asq x ∂μ := by
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  let n : ℝ := Module.finrank ℝ E
  let q := normGradSqFun g f
  let R := metricScalarAt g
  let Asq := fun x => normSq0S g x 2 (metricRicciAt g x)
  let F := fun x => -((α * n / 2 - 1) * R x + 2 * τ * Asq x - α * τ * (R x) ^ 2 +
    (α ^ 2 - α) * τ * R x * q x)
  have ha : 0 ≤ α := hα.1
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hτ hu hpos
  have hq : Continuous q := (normGradSqFun_contMDiff g hf).continuous
  have hR : Continuous R := (metricScalar_smooth g).continuous
  have hA : Continuous Asq := by
    simpa only [metricRicci_apply] using
      (Tensor.RSTensor.normSq0S_smooth g (metricRicci g)).continuous
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hp (x : M) : F x ≤ (n / 2 + α * n ^ 2 / 8) / τ +
      (0 : ℝ) * normSq0S g x 2 (hessTensorAt g f x) +
      (α * τ / 2) * (q x) ^ 2 + (2 * n * α * τ) * Asq x := by
    have hh := weighted_scalar_source_le g f hτ ⟨ha, hα.2.trans (by norm_num)⟩ x
    dsimp only at hh
    change F x ≤ _ at hh
    nlinarith only [hh]
  have hh := integrate_source_bound g hτ hu hpos hα.2 hF
    (show 0 ≤ α * τ / 2 by positivity) hp
  dsimp only at hh ⊢
  convert hh using 1
  ring

end DifferentialGeometry.PDE.RicciFlow.Entropy
