/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.WeightedEnergySource
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.WeightedGradient

/-!
# Integrated coercivity for the weighted energy source

An explicit small exponential parameter absorbs the error energies into
negative Hessian and Ricci squares. This is the static slice estimate used
before time-cutoff integration in Bamler III `Prop_improved_L2`.
-/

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

/-- Small-exponent absorption leaves a definite negative Hessian/Ricci
energy. The scale and dimension are unrestricted, including dimension zero. -/
theorem integral_density_exp_energy_source_le
    (g : SmoothRiemannianMetric I M) {τ α B : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hα : α ∈ Icc (0 : ℝ) (1 / (2560 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hB : 0 ≤ B) (hflower : ∀ x, -B ≤ perelmanPotential (Module.finrank ℝ E) τ u x)
    (hv : ∀ x, perelmanDifferentialBracket g τ
      (perelmanPotential (Module.finrank ℝ E) τ u) x ≤ 0) :
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    let n : ℝ := Module.finrank ℝ E
    let w := perelmanDifferentialBracket g τ f
    let q := normGradSqFun g f
    let R := metricScalarAt g
    let Hsq := fun x => normSq0S g x 2 (hessTensorAt g f x)
    let Asq := fun x => normSq0S g x 2 (metricRicciAt g x)
    let D := fun x => normSq0S g x 2 (metricRicciAt g x + hessTensorAt g f x -
      (1 / (2 * τ)) • metricTensor0S g x)
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    (∫ x, u x * Real.exp (α * f x) *
      -((α * (-w x / τ + f x / τ - n / (2 * τ)) - α ^ 2 * q x) * w x +
        2 * τ * D x + (α * n / 2 - 1) * R x + 2 * τ * Asq x - α * τ * (R x) ^ 2 +
        (α ^ 2 - α) * τ * R x * q x) ∂μ) ≤
    (((8 * B ^ 2 + 40 * n ^ 2) * α + 5 * n / 8) / τ) *
      (∫ x, u x * Real.exp (α * f x) ∂μ) -
      (τ / 8) * ∫ x, u x * Real.exp (α * f x) * (Hsq x + Asq x) ∂μ := by
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  let n : ℝ := Module.finrank ℝ E
  let w := perelmanDifferentialBracket g τ f
  let q := normGradSqFun g f
  let R := metricScalarAt g
  let Hsq := fun x => normSq0S g x 2 (hessTensorAt g f x)
  let Asq := fun x => normSq0S g x 2 (metricRicciAt g x)
  let D := fun x => normSq0S g x 2 (metricRicciAt g x + hessTensorAt g f x -
    (1 / (2 * τ)) • metricTensor0S g x)
  let F := fun x => -((α * (-w x / τ + f x / τ - n / (2 * τ)) - α ^ 2 * q x) * w x +
    2 * τ * D x + (α * n / 2 - 1) * R x + 2 * τ * Asq x - α * τ * (R x) ^ 2 +
    (α ^ 2 - α) * τ * R x * q x)
  let ρ := fun x => u x * Real.exp (α * f x)
  let C := ((8 * B ^ 2 + 40 * n ^ 2) * α + 5 * n / 8) / τ
  let aH := 160 * n * α * τ - τ / 4
  let aQ := 40 * α * τ
  let aA := 42 * n * α * τ - τ / 2
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have ha : 0 ≤ α := hα.1
  have hsmall : α * (2560 * (n + 2)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hα.2
  have hna : 0 ≤ n * α := mul_nonneg hn ha
  have hquarter : α ≤ 1 / 4 := by nlinarith only [hsmall, hna]
  have hone : α ≤ 1 := hquarter.trans (by norm_num)
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hτ hu hpos
  have hfc : Continuous f := hf.continuous
  have hw : Continuous w := (perelmanDifferentialBracket_contMDiff g τ hf).continuous
  have hq : Continuous q := (normGradSqFun_contMDiff g hf).continuous
  have hR : Continuous R := (metricScalar_smooth g).continuous
  have hH : Continuous Hsq := (normSq_hessTensorAt_contMDiff g hf).continuous
  have hA : Continuous Asq := by
    simpa only [metricRicci_apply] using
      (Tensor.RSTensor.normSq0S_smooth g (metricRicci g)).continuous
  have hD : Continuous D := (normSq_ricciHessian_shift_contMDiff g hf (1 / (2 * τ))).continuous
  have hF : Continuous F := by
    dsimp only [F]
    fun_prop
  have hρ : Continuous ρ := hu.continuous.mul
    (Real.continuous_exp.comp (continuous_const.mul hf.continuous))
  have hρpos (x : M) : 0 ≤ ρ x := (mul_pos (hpos x) (Real.exp_pos _)).le
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i0 := (hi hρ).const_mul C
  have iH := (hi (hρ.mul hH)).const_mul aH
  have iQ := (hi (hρ.mul (hq.pow 2))).const_mul aQ
  have iA := (hi (hρ.mul hA)).const_mul aA
  have hp (x : M) : ρ x * F x ≤ C * ρ x + aH * (ρ x * Hsq x) +
      aQ * (ρ x * (q x) ^ 2) + aA * (ρ x * Asq x) := by
    have h := mul_le_mul_of_nonneg_left
      (weighted_energy_source_le g hf hτ ⟨ha, hone⟩ hB x (hflower x) (hv x)) (hρpos x)
    change ρ x * F x ≤ ρ x * (C + aH * Hsq x + aQ * (q x) ^ 2 + aA * Asq x) at h
    nlinarith only [h]
  have hint := integral_mono (hi (hρ.mul hF)) (((i0.add iH).add iQ).add iA) hp
  erw [integral_add ((i0.add iH).add iQ) iA, integral_add (i0.add iH) iQ,
    integral_add i0 iH] at hint
  simp only [integral_const_mul, Pi.mul_apply, Pi.pow_apply] at hint
  have hQ := mul_le_mul_of_nonneg_left
    (integral_density_exp_gradient_four_le_hessian g (Module.finrank ℝ E) hτ hu hpos hquarter)
    (show 0 ≤ aQ by dsimp only [aQ]; positivity)
  change aQ * (∫ x, ρ x * (q x) ^ 2 ∂μ) ≤
    aQ * (4 * (n + 4) * ∫ x, ρ x * Hsq x ∂μ) at hQ
  have hHpos : 0 ≤ ∫ x, ρ x * Hsq x ∂μ :=
    integral_nonneg fun x => mul_nonneg (hρpos x) (normSq0S_nonneg g x 2 _)
  have hApos : 0 ≤ ∫ x, ρ x * Asq x ∂μ :=
    integral_nonneg fun x => mul_nonneg (hρpos x) (normSq0S_nonneg g x 2 _)
  have hcH : 0 ≤ 1 / 8 - 320 * (n + 2) * α := by nlinarith only [hsmall]
  have hcA : 0 ≤ 3 / 8 - 42 * n * α := by nlinarith only [hsmall, hna, ha]
  have habsH := mul_nonneg hcH (mul_nonneg hτ.le hHpos)
  have habsA := mul_nonneg hcA (mul_nonneg hτ.le hApos)
  have hsum : (∫ x, ρ x * (Hsq x + Asq x) ∂μ) =
      (∫ x, ρ x * Hsq x ∂μ) + ∫ x, ρ x * Asq x ∂μ := by
    simp_rw [mul_add]
    exact integral_add (hi (hρ.mul hH)) (hi (hρ.mul hA))
  change (∫ x, ρ x * F x ∂μ) ≤ C * (∫ x, ρ x ∂μ) -
    (τ / 8) * ∫ x, ρ x * (Hsq x + Asq x) ∂μ
  rw [hsum]
  dsimp only [aH, aQ, aA] at hint hQ
  nlinarith only [hint, hQ, habsH, habsA]

end DifferentialGeometry.PDE.RicciFlow.Entropy
