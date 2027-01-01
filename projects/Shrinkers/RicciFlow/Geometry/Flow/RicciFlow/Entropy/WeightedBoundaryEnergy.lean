/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.WeightedSquares

/-!
# Boundary energy control for time cutoffs

The weighted bracket-square estimate and a scalar Young inequality control
`|∫ (w + τR) exp(αf) u dg|` by an arbitrarily small multiple of the
Hessian/Ricci energy. This is the input in Bamler III `eq_tauR_ts`,
`eq_w_ts` and the integration following `eq_nab2f_Ric_ealphf`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

private theorem abs_le_weighted_sq {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    |z| ≤ β * z ^ 2 + 1 / β := by
  have h : 0 ≤ β ^ 2 * z ^ 2 - 2 * β * |z| + 1 := by
    calc
      0 ≤ (β * |z| - 1) ^ 2 := sq_nonneg _
      _ = _ := by rw [sub_sq, mul_pow, sq_abs]; ring
  have hp := mul_nonneg hβ.le (abs_nonneg z)
  apply (mul_le_mul_iff_right₀ hβ).mp
  have he : β * (β * z ^ 2 + 1 / β) = β ^ 2 * z ^ 2 + 1 := by field_simp [hβ.ne']
  rw [he]
  nlinarith only [h, hp]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The sum of the separate absolute bracket and scaled scalar energies is
controlled by any positive multiple of the Hessian/Ricci square integral. -/
theorem integral_density_exp_abs_bracket_scalar_le
    (g : SmoothRiemannianMetric I M) {τ α B β : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hα : α ≤ 1 / 4) (hB : 0 ≤ B) (hβ : 0 < β)
    (hflower : ∀ x, -B ≤ perelmanPotential (Module.finrank ℝ E) τ u x)
    (hv : ∀ x, perelmanDifferentialBracket g τ
      (perelmanPotential (Module.finrank ℝ E) τ u) x ≤ 0) :
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    let n : ℝ := Module.finrank ℝ E
    let w := perelmanDifferentialBracket g τ f
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    (∫ x, u x * Real.exp (α * f x) * (|w x| + |τ * metricScalarAt g x|) ∂μ) ≤
      (β * (5 * B ^ 2 + 25 * n ^ 2) + 2 / β) *
        (∫ x, u x * Real.exp (α * f x) ∂μ) +
      (200 * (n + 2) * β * τ ^ 2) * ∫ x, u x * Real.exp (α * f x) *
        (normSq0S g x 2 (hessTensorAt g f x) + normSq0S g x 2 (metricRicciAt g x)) ∂μ := by
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  let n : ℝ := Module.finrank ℝ E
  let w := perelmanDifferentialBracket g τ f
  let R := metricScalarAt g
  let Hsq := fun x => normSq0S g x 2 (hessTensorAt g f x)
  let Asq := fun x => normSq0S g x 2 (metricRicciAt g x)
  let ρ := fun x => u x * Real.exp (α * f x)
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hτ hu hpos
  have hw : Continuous w := (perelmanDifferentialBracket_contMDiff g τ hf).continuous
  have hR : Continuous R := (metricScalar_smooth g).continuous
  have hH : Continuous Hsq := (normSq_hessTensorAt_contMDiff g hf).continuous
  have hA : Continuous Asq := by
    simpa only [metricRicci_apply] using
      (Tensor.RSTensor.normSq0S_smooth g (metricRicci g)).continuous
  have hρ : Continuous ρ := hu.continuous.mul
    (Real.continuous_exp.comp (continuous_const.mul hf.continuous))
  have hρpos (x : M) : 0 ≤ ρ x := (mul_pos (hpos x) (Real.exp_pos _)).le
  have hi {v : M → ℝ} (hc : Continuous v) : Integrable v μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iW := (hi (hρ.mul (hw.pow 2))).const_mul β
  have iA := (hi (hρ.mul hA)).const_mul (β * τ ^ 2 * n)
  have i0 := (hi hρ).const_mul (2 / β)
  have hp (x : M) : ρ x * (|w x| + |τ * R x|) ≤
      β * (ρ x * (w x) ^ 2) + (β * τ ^ 2 * n) * (ρ x * Asq x) + (2 / β) * ρ x := by
    have h1 := abs_le_weighted_sq hβ (w x)
    have h2 := abs_le_weighted_sq hβ (τ * R x)
    have htrace := mul_le_mul_of_nonneg_left (scalar_sq_le_dim_mul_normSq_ricci g x)
      (show 0 ≤ β * τ ^ 2 by positivity)
    have hh : |w x| + |τ * R x| ≤ β * (w x) ^ 2 + β * τ ^ 2 * n * Asq x + 2 / β := by
      change β * τ ^ 2 * (R x) ^ 2 ≤ β * τ ^ 2 * (n * Asq x) at htrace
      have hdiv : 1 / β + 1 / β = 2 / β := by ring
      nlinarith only [h1, h2, htrace, hdiv]
    have h := mul_le_mul_of_nonneg_left hh (hρpos x)
    nlinarith only [h]
  have hint := integral_mono (hi (hρ.mul (hw.abs.add (continuous_const.mul hR).abs)))
    ((iW.add iA).add i0) hp
  erw [integral_add (iW.add iA) i0, integral_add iW iA] at hint
  simp only [integral_const_mul, Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hint
  have hbound := mul_le_mul_of_nonneg_left
    (integral_density_exp_bracket_sq_le g hτ hu hpos hα hB hflower hv) hβ.le
  change β * (∫ x, ρ x * (w x) ^ 2 ∂μ) ≤ β *
    ((5 * B ^ 2 + 25 * n ^ 2) * (∫ x, ρ x ∂μ) +
      (200 * (n + 2) * τ ^ 2) * (∫ x, ρ x * Hsq x ∂μ) +
      (25 * n * τ ^ 2) * ∫ x, ρ x * Asq x ∂μ) at hbound
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hApos : 0 ≤ ∫ x, ρ x * Asq x ∂μ :=
    integral_nonneg fun x => mul_nonneg (hρpos x) (normSq0S_nonneg g x 2 _)
  have hslack := mul_nonneg (show 0 ≤ (174 * n + 400) * β * τ ^ 2 by positivity) hApos
  have hsum : (∫ x, ρ x * (Hsq x + Asq x) ∂μ) =
      (∫ x, ρ x * Hsq x ∂μ) + ∫ x, ρ x * Asq x ∂μ := by
    simp_rw [mul_add]
    exact integral_add (hi (hρ.mul hH)) (hi (hρ.mul hA))
  change (∫ x, ρ x * (|w x| + |τ * R x|) ∂μ) ≤
    (β * (5 * B ^ 2 + 25 * n ^ 2) + 2 / β) * (∫ x, ρ x ∂μ) +
    (200 * (n + 2) * β * τ ^ 2) * ∫ x, ρ x * (Hsq x + Asq x) ∂μ
  rw [hsum]
  nlinarith only [hint, hbound, hslack]

/-- The combined weighted energy is controlled by any positive multiple
of the Hessian/Ricci square integral, with an explicit mass error. -/
theorem abs_integral_density_exp_energy_le
    (g : SmoothRiemannianMetric I M) {τ α B β : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hα : α ≤ 1 / 4) (hB : 0 ≤ B) (hβ : 0 < β)
    (hflower : ∀ x, -B ≤ perelmanPotential (Module.finrank ℝ E) τ u x)
    (hv : ∀ x, perelmanDifferentialBracket g τ
      (perelmanPotential (Module.finrank ℝ E) τ u) x ≤ 0) :
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    let n : ℝ := Module.finrank ℝ E
    let w := perelmanDifferentialBracket g τ f
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    |∫ x, u x * Real.exp (α * f x) * (w x + τ * metricScalarAt g x) ∂μ| ≤
      (β * (5 * B ^ 2 + 25 * n ^ 2) + 2 / β) *
        (∫ x, u x * Real.exp (α * f x) ∂μ) +
      (200 * (n + 2) * β * τ ^ 2) * ∫ x, u x * Real.exp (α * f x) *
        (normSq0S g x 2 (hessTensorAt g f x) + normSq0S g x 2 (metricRicciAt g x)) ∂μ := by
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  let w := perelmanDifferentialBracket g τ f
  let R := metricScalarAt g
  let ρ := fun x => u x * Real.exp (α * f x)
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hτ hu hpos
  have hw : Continuous w := (perelmanDifferentialBracket_contMDiff g τ hf).continuous
  have hR : Continuous R := (metricScalar_smooth g).continuous
  have hρ : Continuous ρ := hu.continuous.mul
    (Real.continuous_exp.comp (continuous_const.mul hf.continuous))
  have hi {v : M → ℝ} (hc : Continuous v) : Integrable v μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have habs : |∫ x, ρ x * (w x + τ * R x) ∂μ| ≤
      ∫ x, |ρ x * (w x + τ * R x)| ∂μ := abs_integral_le_integral_abs
  have hmono : (∫ x, |ρ x * (w x + τ * R x)| ∂μ) ≤
      ∫ x, ρ x * (|w x| + |τ * R x|) ∂μ := by
    apply integral_mono (hi ((hρ.mul (hw.add (continuous_const.mul hR))).abs))
      (hi (hρ.mul (hw.abs.add (continuous_const.mul hR).abs)))
    intro x
    change |ρ x * (w x + τ * R x)| ≤ ρ x * (|w x| + |τ * R x|)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ ρ x from (mul_pos (hpos x) (Real.exp_pos _)).le)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_pos (hpos x) (Real.exp_pos _)).le
  exact (habs.trans hmono).trans
    (integral_density_exp_abs_bracket_scalar_le g hτ hu hpos hα hB hβ hflower hv)

end DifferentialGeometry.PDE.RicciFlow.Entropy
