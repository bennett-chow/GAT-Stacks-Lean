/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.PotentialSquare
import RicciFlow.Geometry.Curvature.RicciHessianCoercivity

/-!
# Coercivity of the weighted Perelman and scalar energy source

The source is the negative physical-time derivative integrand of
`∫ (w + τR) exp(αf) dν`. Its pointwise estimate precedes the integration
and small-exponent absorption in Bamler III `Prop_improved_L2`.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

private theorem bracket_source_mul_scale_le {τ α n w f q : ℝ}
    (hτ : 0 < τ) (hα : 0 ≤ α) (hn : 0 ≤ n) (hw : w ≤ 0) (hq : 0 ≤ q) :
    τ * (-((α * (-w / τ + f / τ - n / (2 * τ)) - α ^ 2 * q) * w)) ≤
      α * ((3 / 2 : ℝ) * w ^ 2 + (1 / 2 : ℝ) * f ^ 2) := by
  have h1 := mul_nonneg hα (sq_nonneg (f + w))
  have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα hn) hw
  have h3 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (sq_nonneg α) hτ.le) hq) hw
  have he : τ * (-((α * (-w / τ + f / τ - n / (2 * τ)) - α ^ 2 * q) * w)) =
      α * w ^ 2 - α * f * w + α * n * w / 2 + α ^ 2 * τ * q * w := by
    field_simp [hτ.ne']
    ring
  rw [he]
  nlinarith only [h1, h2, h3]

private theorem scalar_error_mul_scale_le {τ α n R q : ℝ}
    (hα : 0 ≤ α) (ha : α ≤ 1) :
    τ * (α * τ * R ^ 2 + α * (1 - α) * τ * R * q - α * n * R / 2) ≤
      2 * α * τ ^ 2 * R ^ 2 + α * τ ^ 2 * q ^ 2 / 2 + α * n ^ 2 / 8 := by
  have h1 := mul_nonneg (show 0 ≤ α * (1 - α) * τ ^ 2 by positivity)
    (sq_nonneg (R - q))
  have h2 := mul_nonneg (show 0 ≤ α ^ 2 * τ ^ 2 by positivity)
    (add_nonneg (sq_nonneg R) (sq_nonneg q))
  have h3 := mul_nonneg hα (sq_nonneg (2 * τ * R + n))
  nlinarith only [h1, h2, h3]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- The exact combined weighted energy source is bounded by explicit
Hessian, gradient and Ricci squares. This pointwise estimate requires no
flow equation or compactness. -/
theorem weighted_energy_source_le
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {τ α B : ℝ} (hτ : 0 < τ)
    (hα : α ∈ Icc (0 : ℝ) 1) (hB : 0 ≤ B) (x : M)
    (hflower : -B ≤ f x) (hw : perelmanDifferentialBracket g τ f x ≤ 0) :
    let n : ℝ := Module.finrank ℝ E
    let w := perelmanDifferentialBracket g τ f x
    let q := normGradSqFun g f x
    let R := metricScalarAt g x
    let Hsq := normSq0S g x 2 (hessTensorAt g f x)
    let Asq := normSq0S g x 2 (metricRicciAt g x)
    let D := normSq0S g x 2 (metricRicciAt g x + hessTensorAt g f x -
      (1 / (2 * τ)) • metricTensor0S g x);
    -((α * (-w / τ + f x / τ - n / (2 * τ)) - α ^ 2 * q) * w +
      2 * τ * D + (α * n / 2 - 1) * R + 2 * τ * Asq - α * τ * R ^ 2 +
      (α ^ 2 - α) * τ * R * q) ≤
    ((8 * B ^ 2 + 40 * n ^ 2) * α + 5 * n / 8) / τ +
      (160 * n * α * τ - τ / 4) * Hsq + 40 * α * τ * q ^ 2 +
      (42 * n * α * τ - τ / 2) * Asq := by
  let n : ℝ := Module.finrank ℝ E
  let w := perelmanDifferentialBracket g τ f x
  let q := normGradSqFun g f x
  let R := metricScalarAt g x
  let Hsq := normSq0S g x 2 (hessTensorAt g f x)
  let Asq := normSq0S g x 2 (metricRicciAt g x)
  let D := normSq0S g x 2 (metricRicciAt g x + hessTensorAt g f x -
    (1 / (2 * τ)) • metricTensor0S g x)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have ha : 0 ≤ α := hα.1
  have hq : 0 ≤ q := metric_inner_self_nonneg g x (gradientFun g f x)
  have hb := bracket_source_mul_scale_le (f := f x) hτ hα.1 hn hw hq
  have hr := scalar_error_mul_scale_le (τ := τ) (n := n) (R := R) (q := q) hα.1 hα.2
  have hF := mul_le_mul_of_nonneg_left
    (potential_sq_le_of_bracket_nonpos g hf hB x hflower hw) hα.1
  have hW := mul_le_mul_of_nonneg_left
    (bracket_sq_le_hessian_gradient_scalar_potential g hf τ x) hα.1
  have hR := mul_le_mul_of_nonneg_left (scalar_sq_le_dim_mul_normSq_ricci g x)
    (show 0 ≤ 42 * α * τ ^ 2 by positivity)
  have hH := mul_nonneg (show 0 ≤ n * α * τ ^ 2 by positivity)
    (normSq0S_nonneg g x 2 (hessTensorAt g f x))
  have hRR := mul_nonneg (show 0 ≤ α * τ ^ 2 by positivity) (sq_nonneg R)
  have hN := mul_nonneg hα.1 (sq_nonneg n)
  have hc := mul_le_mul_of_nonneg_left (ricci_hessian_dissipation_coercive g f hτ x) hτ.le
  change τ * (-2 * τ * D - 2 * τ * Asq + R) ≤
    τ * (-(τ / 4) * Hsq - (τ / 2) * Asq + 5 * n / (8 * τ)) at hc
  have he : τ * (-(τ / 4) * Hsq - (τ / 2) * Asq + 5 * n / (8 * τ)) =
      -(τ ^ 2 / 4) * Hsq - (τ ^ 2 / 2) * Asq + 5 * n / 8 := by
    field_simp [hτ.ne']
  rw [he] at hc
  change τ * (-((α * (-w / τ + f x / τ - n / (2 * τ)) - α ^ 2 * q) * w)) ≤
    α * ((3 / 2 : ℝ) * w ^ 2 + (1 / 2 : ℝ) * (f x) ^ 2) at hb
  change α * (f x) ^ 2 ≤ α * (B ^ 2 + 4 * n ^ 2 + 16 * n * τ ^ 2 * Hsq +
    4 * τ ^ 2 * q ^ 2 + 4 * τ ^ 2 * R ^ 2) at hF
  change α * w ^ 2 ≤ α * (20 * n * τ ^ 2 * Hsq + 5 * τ ^ 2 * q ^ 2 +
    5 * τ ^ 2 * R ^ 2 + 5 * (f x) ^ 2 + 5 * n ^ 2) at hW
  change 42 * α * τ ^ 2 * R ^ 2 ≤ 42 * α * τ ^ 2 * (n * Asq) at hR
  dsimp only
  change -((α * (-w / τ + f x / τ - n / (2 * τ)) - α ^ 2 * q) * w +
    2 * τ * D + (α * n / 2 - 1) * R + 2 * τ * Asq - α * τ * R ^ 2 +
    (α ^ 2 - α) * τ * R * q) ≤
    ((8 * B ^ 2 + 40 * n ^ 2) * α + 5 * n / 8) / τ +
      (160 * n * α * τ - τ / 4) * Hsq + 40 * α * τ * q ^ 2 +
      (42 * n * α * τ - τ / 2) * Asq
  apply (mul_le_mul_iff_right₀ hτ).mp
  have ht : τ * (((8 * B ^ 2 + 40 * n ^ 2) * α + 5 * n / 8) / τ +
      (160 * n * α * τ - τ / 4) * Hsq + 40 * α * τ * q ^ 2 +
      (42 * n * α * τ - τ / 2) * Asq) =
      (8 * B ^ 2 + 40 * n ^ 2) * α + 5 * n / 8 +
      (160 * n * α * τ ^ 2 - τ ^ 2 / 4) * Hsq + 40 * α * τ ^ 2 * q ^ 2 +
      (42 * n * α * τ ^ 2 - τ ^ 2 / 2) * Asq := by
    field_simp [hτ.ne']
  rw [ht]
  nlinarith only [hb, hr, hc, hF, hW, hR, hH, hRR, hN]

/-- An upper bound for the separate negative weighted bracket derivative
source. No small-exponent restriction or flow equation is needed here. -/
theorem weighted_bracket_source_le
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {τ α B : ℝ} (hτ : 0 < τ)
    (hα : 0 ≤ α) (hB : 0 ≤ B) (x : M)
    (hflower : -B ≤ f x) (hw : perelmanDifferentialBracket g τ f x ≤ 0) :
    let n : ℝ := Module.finrank ℝ E
    let w := perelmanDifferentialBracket g τ f x
    let q := normGradSqFun g f x
    let Hsq := normSq0S g x 2 (hessTensorAt g f x)
    let Asq := normSq0S g x 2 (metricRicciAt g x)
    let D := normSq0S g x 2 (metricRicciAt g x + hessTensorAt g f x -
      (1 / (2 * τ)) • metricTensor0S g x);
    -((α * (-w / τ + f x / τ - n / (2 * τ)) - α ^ 2 * q) * w + 2 * τ * D) ≤
      α * (8 * B ^ 2 + 40 * n ^ 2) / τ + 160 * n * α * τ * Hsq +
        40 * α * τ * q ^ 2 + 40 * n * α * τ * Asq := by
  let n : ℝ := Module.finrank ℝ E
  let w := perelmanDifferentialBracket g τ f x
  let q := normGradSqFun g f x
  let R := metricScalarAt g x
  let Hsq := normSq0S g x 2 (hessTensorAt g f x)
  let Asq := normSq0S g x 2 (metricRicciAt g x)
  let D := normSq0S g x 2 (metricRicciAt g x + hessTensorAt g f x -
    (1 / (2 * τ)) • metricTensor0S g x)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hb := bracket_source_mul_scale_le (f := f x) hτ hα hn hw (normGradSqFun_nonneg g f x)
  have hF := mul_le_mul_of_nonneg_left
    (potential_sq_le_of_bracket_nonpos g hf hB x hflower hw) hα
  have hW := mul_le_mul_of_nonneg_left
    (bracket_sq_le_hessian_gradient_scalar_potential g hf τ x) hα
  have hR := mul_le_mul_of_nonneg_left (scalar_sq_le_dim_mul_normSq_ricci g x)
    (show 0 ≤ 40 * α * τ ^ 2 by positivity)
  have hH := mul_nonneg (show 0 ≤ n * α * τ ^ 2 by positivity)
    (normSq0S_nonneg g x 2 (hessTensorAt g f x))
  have hA := mul_nonneg (show 0 ≤ n * α * τ ^ 2 by positivity)
    (normSq0S_nonneg g x 2 (metricRicciAt g x))
  have hQ := mul_nonneg (show 0 ≤ α * τ ^ 2 by positivity) (sq_nonneg q)
  have hN := mul_nonneg hα (sq_nonneg n)
  have hD := mul_nonneg (sq_nonneg τ)
    (normSq0S_nonneg g x 2 (metricRicciAt g x + hessTensorAt g f x -
      (1 / (2 * τ)) • metricTensor0S g x))
  change τ * (-((α * (-w / τ + f x / τ - n / (2 * τ)) - α ^ 2 * q) * w)) ≤
    α * ((3 / 2 : ℝ) * w ^ 2 + (1 / 2 : ℝ) * (f x) ^ 2) at hb
  change α * (f x) ^ 2 ≤ α * (B ^ 2 + 4 * n ^ 2 + 16 * n * τ ^ 2 * Hsq +
    4 * τ ^ 2 * q ^ 2 + 4 * τ ^ 2 * R ^ 2) at hF
  change α * w ^ 2 ≤ α * (20 * n * τ ^ 2 * Hsq + 5 * τ ^ 2 * q ^ 2 +
    5 * τ ^ 2 * R ^ 2 + 5 * (f x) ^ 2 + 5 * n ^ 2) at hW
  change 40 * α * τ ^ 2 * R ^ 2 ≤ 40 * α * τ ^ 2 * (n * Asq) at hR
  change -((α * (-w / τ + f x / τ - n / (2 * τ)) - α ^ 2 * q) * w + 2 * τ * D) ≤
    α * (8 * B ^ 2 + 40 * n ^ 2) / τ + 160 * n * α * τ * Hsq +
      40 * α * τ * q ^ 2 + 40 * n * α * τ * Asq
  apply (mul_le_mul_iff_right₀ hτ).mp
  have he : τ * (α * (8 * B ^ 2 + 40 * n ^ 2) / τ + 160 * n * α * τ * Hsq +
      40 * α * τ * q ^ 2 + 40 * n * α * τ * Asq) =
      α * (8 * B ^ 2 + 40 * n ^ 2) + 160 * n * α * τ ^ 2 * Hsq +
        40 * α * τ ^ 2 * q ^ 2 + 40 * n * α * τ ^ 2 * Asq := by
    field_simp [hτ.ne']
  rw [he]
  nlinarith only [hb, hF, hW, hR, hH, hA, hQ, hN, hD]

omit [T2Space M] [I.Boundaryless] in
/-- An upper bound for the separate negative weighted scalar derivative
source, before weighted spatial integration. -/
theorem weighted_scalar_source_le
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) {τ α : ℝ} (hτ : 0 < τ)
    (hα : α ∈ Icc (0 : ℝ) 1) (x : M) :
    let n : ℝ := Module.finrank ℝ E
    let q := normGradSqFun g f x
    let R := metricScalarAt g x
    let Asq := normSq0S g x 2 (metricRicciAt g x);
    -((α * n / 2 - 1) * R + 2 * τ * Asq - α * τ * R ^ 2 +
      (α ^ 2 - α) * τ * R * q) ≤
      2 * n * α * τ * Asq + α * τ * q ^ 2 / 2 + (n / 2 + α * n ^ 2 / 8) / τ := by
  let n : ℝ := Module.finrank ℝ E
  let q := normGradSqFun g f x
  let R := metricScalarAt g x
  let Asq := normSq0S g x 2 (metricRicciAt g x)
  have ha : 0 ≤ α := hα.1
  have herr := scalar_error_mul_scale_le (τ := τ) (n := n) (R := R) (q := q) hα.1 hα.2
  have hR := mul_le_mul_of_nonneg_left
    ((le_abs_self R).trans (abs_scalar_le_scale_ricci_square g hτ x)) hτ.le
  change τ * R ≤ τ * (τ / 2 * Asq + n / (2 * τ)) at hR
  have heR : τ * (τ / 2 * Asq + n / (2 * τ)) = τ ^ 2 / 2 * Asq + n / 2 := by
    field_simp [hτ.ne']
  rw [heR] at hR
  have htrace := mul_le_mul_of_nonneg_left (scalar_sq_le_dim_mul_normSq_ricci g x)
    (show 0 ≤ 2 * α * τ ^ 2 by positivity)
  change 2 * α * τ ^ 2 * R ^ 2 ≤ 2 * α * τ ^ 2 * (n * Asq) at htrace
  have hA := mul_nonneg (sq_nonneg τ) (normSq0S_nonneg g x 2 (metricRicciAt g x))
  change -((α * n / 2 - 1) * R + 2 * τ * Asq - α * τ * R ^ 2 +
    (α ^ 2 - α) * τ * R * q) ≤
    2 * n * α * τ * Asq + α * τ * q ^ 2 / 2 + (n / 2 + α * n ^ 2 / 8) / τ
  apply (mul_le_mul_iff_right₀ hτ).mp
  have he : τ * (2 * n * α * τ * Asq + α * τ * q ^ 2 / 2 +
      (n / 2 + α * n ^ 2 / 8) / τ) =
      2 * n * α * τ ^ 2 * Asq + α * τ ^ 2 * q ^ 2 / 2 + n / 2 + α * n ^ 2 / 8 := by
    field_simp [hτ.ne']
    ring
  rw [he]
  nlinarith only [herr, hR, htrace, hA]

end DifferentialGeometry.PDE.RicciFlow.Entropy
