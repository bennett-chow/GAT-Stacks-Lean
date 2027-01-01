/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.PotentialSquare
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.WeightedGradient
import RicciFlow.Geometry.Curvature.RicciHessianCoercivity

/-!
# Exponentially weighted potential and bracket squares

The pointwise bounds in Bamler III `eq_f_square_bound` and
`eq_int_M_ealph_computation` combine with `eq_nabf4_nab2f2` to control
both squares by the actual Hessian and Ricci energies, with explicit constants.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Manifold DifferentialGeometry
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

private theorem integrate_square_bound
    (g : SmoothRiemannianMetric I M) {τ α : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hα : α ≤ 1 / 4) {χ : M → ℝ} (hχ : Continuous χ)
    {C a b c : ℝ} (hb : 0 ≤ b)
    (hbound : ∀ x, χ x ≤ C +
      a * normSq0S g x 2 (hessTensorAt g (perelmanPotential (Module.finrank ℝ E) τ u) x) +
      b * (normGradSqFun g (perelmanPotential (Module.finrank ℝ E) τ u) x) ^ 2 +
      c * normSq0S g x 2 (metricRicciAt g x)) :
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    (∫ x, u x * Real.exp (α * f x) * χ x ∂μ) ≤
      C * (∫ x, u x * Real.exp (α * f x) ∂μ) +
      (a + 4 * ((Module.finrank ℝ E : ℝ) + 4) * b) *
        (∫ x, u x * Real.exp (α * f x) * normSq0S g x 2 (hessTensorAt g f x) ∂μ) +
      c * ∫ x, u x * Real.exp (α * f x) * normSq0S g x 2 (metricRicciAt g x) ∂μ := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  let w := fun x => u x * Real.exp (α * f x)
  let Hsq := fun x => normSq0S g x 2 (hessTensorAt g f x)
  let Asq := fun x => normSq0S g x 2 (metricRicciAt g x)
  let q := normGradSqFun g f
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hτ hu hpos
  have hw : Continuous w := hu.continuous.mul
    (Real.continuous_exp.comp (continuous_const.mul hf.continuous))
  have hH : Continuous Hsq := (normSq_hessTensorAt_contMDiff g hf).continuous
  have hA : Continuous Asq := by
    simpa only [metricRicci_apply] using
      (Tensor.RSTensor.normSq0S_smooth g (metricRicci g)).continuous
  have hq : Continuous q := (normGradSqFun_contMDiff g hf).continuous
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i0 := (hi hw).const_mul C
  have iH := (hi (hw.mul hH)).const_mul a
  have iQ := (hi (hw.mul (hq.pow 2))).const_mul b
  have iA := (hi (hw.mul hA)).const_mul c
  have hint := integral_mono (hi (hw.mul hχ)) (((i0.add iH).add iQ).add iA)
    (fun x => show w x * χ x ≤ C * w x + a * (w x * Hsq x) +
        b * (w x * (q x) ^ 2) + c * (w x * Asq x) from by
      have h := mul_le_mul_of_nonneg_left (hbound x)
        (show 0 ≤ w x from (mul_pos (hpos x) (Real.exp_pos _)).le)
      change w x * χ x ≤ w x * (C + a * Hsq x + b * (q x) ^ 2 + c * Asq x) at h
      nlinarith only [h])
  erw [integral_add ((i0.add iH).add iQ) iA, integral_add (i0.add iH) iQ,
    integral_add i0 iH] at hint
  simp only [integral_const_mul] at hint
  have hQ := mul_le_mul_of_nonneg_left
    (integral_density_exp_gradient_four_le_hessian g (Module.finrank ℝ E) hτ hu hpos hα) hb
  change b * (∫ x, w x * (q x) ^ 2 ∂μ) ≤
    b * (4 * ((Module.finrank ℝ E : ℝ) + 4) * ∫ x, w x * Hsq x ∂μ) at hQ
  change (∫ x, w x * χ x ∂μ) ≤ C * (∫ x, w x ∂μ) +
    (a + 4 * ((Module.finrank ℝ E : ℝ) + 4) * b) * (∫ x, w x * Hsq x ∂μ) +
    c * ∫ x, w x * Asq x ∂μ
  simp only [Pi.mul_apply, Pi.pow_apply] at hint
  nlinarith only [hint, hQ]

/-- Weighted potential-square control by mass and the intrinsic Hessian/Ricci
energies. No probability normalization or Ricci-flow equation is needed. -/
theorem integral_density_exp_potential_sq_le
    (g : SmoothRiemannianMetric I M) {τ α B : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hα : α ≤ 1 / 4) (hB : 0 ≤ B)
    (hflower : ∀ x, -B ≤ perelmanPotential (Module.finrank ℝ E) τ u x)
    (hv : ∀ x, perelmanDifferentialBracket g τ
      (perelmanPotential (Module.finrank ℝ E) τ u) x ≤ 0) :
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    let n : ℝ := Module.finrank ℝ E
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    (∫ x, u x * Real.exp (α * f x) * (f x) ^ 2 ∂μ) ≤
      (B ^ 2 + 4 * n ^ 2) * (∫ x, u x * Real.exp (α * f x) ∂μ) +
      (32 * (n + 2) * τ ^ 2) *
        (∫ x, u x * Real.exp (α * f x) * normSq0S g x 2 (hessTensorAt g f x) ∂μ) +
      (4 * n * τ ^ 2) *
        ∫ x, u x * Real.exp (α * f x) * normSq0S g x 2 (metricRicciAt g x) ∂μ := by
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  let n : ℝ := Module.finrank ℝ E
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hτ hu hpos
  have hp (x : M) : (f x) ^ 2 ≤ B ^ 2 + 4 * n ^ 2 +
      (16 * n * τ ^ 2) * normSq0S g x 2 (hessTensorAt g f x) +
      (4 * τ ^ 2) * (normGradSqFun g f x) ^ 2 +
      (4 * n * τ ^ 2) * normSq0S g x 2 (metricRicciAt g x) := by
    have h := potential_sq_le_of_bracket_nonpos g hf hB x (hflower x) (hv x)
    have hr := mul_le_mul_of_nonneg_left (scalar_sq_le_dim_mul_normSq_ricci g x)
      (show 0 ≤ 4 * τ ^ 2 by positivity)
    dsimp only [n, f]
    nlinarith only [h, hr]
  have hh := integrate_square_bound g hτ hu hpos hα (hf.continuous.pow 2)
    (show 0 ≤ 4 * τ ^ 2 by positivity) hp
  dsimp only [f, n] at hh ⊢
  simp only [Pi.pow_apply] at hh
  convert hh using 1
  ring

/-- Weighted bracket-square control with explicit dimensional constants.
The canonical potential lower bound is an independent geometric input. -/
theorem integral_density_exp_bracket_sq_le
    (g : SmoothRiemannianMetric I M) {τ α B : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hα : α ≤ 1 / 4) (hB : 0 ≤ B)
    (hflower : ∀ x, -B ≤ perelmanPotential (Module.finrank ℝ E) τ u x)
    (hv : ∀ x, perelmanDifferentialBracket g τ
      (perelmanPotential (Module.finrank ℝ E) τ u) x ≤ 0) :
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    let n : ℝ := Module.finrank ℝ E
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    (∫ x, u x * Real.exp (α * f x) * (perelmanDifferentialBracket g τ f x) ^ 2 ∂μ) ≤
      (5 * B ^ 2 + 25 * n ^ 2) * (∫ x, u x * Real.exp (α * f x) ∂μ) +
      (200 * (n + 2) * τ ^ 2) *
        (∫ x, u x * Real.exp (α * f x) * normSq0S g x 2 (hessTensorAt g f x) ∂μ) +
      (25 * n * τ ^ 2) *
        ∫ x, u x * Real.exp (α * f x) * normSq0S g x 2 (metricRicciAt g x) ∂μ := by
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  let n : ℝ := Module.finrank ℝ E
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hτ hu hpos
  have hp (x : M) : (perelmanDifferentialBracket g τ f x) ^ 2 ≤
      5 * B ^ 2 + 25 * n ^ 2 +
      (100 * n * τ ^ 2) * normSq0S g x 2 (hessTensorAt g f x) +
      (25 * τ ^ 2) * (normGradSqFun g f x) ^ 2 +
      (25 * n * τ ^ 2) * normSq0S g x 2 (metricRicciAt g x) := by
    have h := bracket_sq_le_hessian_gradient_scalar_potential g hf τ x
    have hfbound := potential_sq_le_of_bracket_nonpos g hf hB x (hflower x) (hv x)
    have hr := mul_le_mul_of_nonneg_left (scalar_sq_le_dim_mul_normSq_ricci g x)
      (show 0 ≤ 25 * τ ^ 2 by positivity)
    dsimp only [n, f]
    nlinarith only [h, hfbound, hr]
  have hh := integrate_square_bound g hτ hu hpos hα
    ((perelmanDifferentialBracket_contMDiff g τ hf).continuous.pow 2)
    (show 0 ≤ 25 * τ ^ 2 by positivity) hp
  dsimp only [f, n] at hh ⊢
  simp only [Pi.pow_apply] at hh
  convert hh using 1
  ring

end DifferentialGeometry.PDE.RicciFlow.Entropy
