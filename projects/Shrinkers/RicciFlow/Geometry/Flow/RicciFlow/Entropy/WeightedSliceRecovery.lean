/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.ExponentialMoments

/-! # Recovering weighted potential, gradient and Laplacian control -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A lower potential bound turns the signed first-moment estimate into
an absolute first-moment estimate, without a loss in the exponent. -/
theorem integral_density_exp_abs_potential_le
    (g : SmoothRiemannianMetric I M) {τ α Rmin B : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hα : α ≤ 1 / 2) (hB : 0 ≤ B)
    (hR : ∀ x, Rmin ≤ metricScalarAt g x)
    (hflower : ∀ x, -B ≤ perelmanPotential (Module.finrank ℝ E) τ u x)
    (hv : ∀ x, perelmanDifferentialBracket g τ
      (perelmanPotential (Module.finrank ℝ E) τ u) x ≤ 0) :
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    (∫ x, u x * Real.exp (α * f x) * |f x|
      ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ((Module.finrank ℝ E : ℝ) - τ * Rmin + 2 * B) *
        ∫ x, u x * Real.exp (α * f x)
          ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  let ρ := fun x => u x * Real.exp (α * f x)
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hτ hu hpos
  have hρ : Continuous ρ := hu.continuous.mul
    (Real.continuous_exp.comp (continuous_const.mul hf.continuous))
  have hi {v : M → ℝ} (hc : Continuous v) : Integrable v μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := integral_mono (hi (hρ.mul hf.continuous.abs))
    ((hi (hρ.mul hf.continuous)).add ((hi hρ).const_mul (2 * B))) (fun x => by
      have habs : |f x| ≤ f x + 2 * B := abs_le.mpr
        ⟨by have hx := hflower x; change -B ≤ f x at hx; linarith only [hx],
          by linarith only [hB]⟩
      have hp : 0 ≤ ρ x := mul_nonneg (hpos x).le (Real.exp_pos _).le
      have hm := mul_le_mul_of_nonneg_left habs hp
      change ρ x * |f x| ≤ ρ x * f x + 2 * B * ρ x
      nlinarith only [hm])
  erw [integral_add (hi (hρ.mul hf.continuous)) ((hi hρ).const_mul (2 * B)),
    integral_const_mul] at hh
  have hs := integral_density_exp_mul_potential_le g hτ hu hpos hα hR hv
  change (∫ x, ρ x * f x ∂μ) ≤
    ((Module.finrank ℝ E : ℝ) - τ * Rmin) * ∫ x, ρ x ∂μ at hs
  change (∫ x, ρ x * |f x| ∂μ) ≤
    ((Module.finrank ℝ E : ℝ) - τ * Rmin + 2 * B) * ∫ x, ρ x ∂μ
  change (∫ x, ρ x * |f x| ∂μ) ≤ (∫ x, ρ x * f x ∂μ) +
    2 * B * ∫ x, ρ x ∂μ at hh
  nlinarith only [hh, hs]

/-- Weighted Green's identity recovers gradient and absolute Laplacian
control from the bracket, scalar curvature and potential. No sign of the
bracket, normalization of the density, or flow equation is assumed. -/
theorem integral_density_exp_gradient_laplacian_le
    (g : SmoothRiemannianMetric I M) {τ α : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hα : α ≤ 1 / 4) :
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    let w := perelmanDifferentialBracket g τ f
    (∫ x, u x * Real.exp (α * f x) *
      (τ * |laplacian (LeviCivita g) g f x| + τ * normGradSqFun g f x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤
      4 * ∫ x, u x * Real.exp (α * f x) *
        (|w x| + |τ * metricScalarAt g x| + |f x| + (Module.finrank ℝ E : ℝ))
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let n : ℝ := Module.finrank ℝ E
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  let ρ := fun x => u x * Real.exp (α * f x)
  let w := perelmanDifferentialBracket g τ f
  let L := laplacian (LeviCivita g) g f
  let q := normGradSqFun g f
  let R := metricScalarAt g
  let U := fun x => τ * (2 * L x - q x)
  let V := fun x => |w x| + |τ * R x| + |f x| + n
  let Q := ∫ x, ρ x * q x ∂μ
  let B := ∫ x, ρ x * V x ∂μ
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hτ hu hpos
  have hρ : Continuous ρ := hu.continuous.mul
    (Real.continuous_exp.comp (continuous_const.mul hf.continuous))
  have hw : Continuous w := (perelmanDifferentialBracket_contMDiff g τ hf).continuous
  have hL : Continuous L := (contMDiff_laplacian_leviCivita g hf).continuous
  have hq : Continuous q := (normGradSqFun_contMDiff g hf).continuous
  have hR : Continuous R := (metricScalar_smooth g).continuous
  have hU : Continuous U := continuous_const.mul ((continuous_const.mul hL).sub hq)
  have hV : Continuous V :=
    ((hw.abs.add (continuous_const.mul hR).abs).add hf.continuous.abs).add continuous_const
  have hi {v : M → ℝ} (hc : Continuous v) : Integrable v μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hρpos (x : M) : 0 ≤ ρ x := mul_nonneg (hpos x).le (Real.exp_pos _).le
  have hqpos (x : M) : 0 ≤ q x := metric_inner_self_nonneg g x (gradientFun g f x)
  have hQpos : 0 ≤ Q := integral_nonneg (fun x => mul_nonneg (hρpos x) (hqpos x))
  have hBpos : 0 ≤ B := integral_nonneg (fun x => mul_nonneg (hρpos x)
    (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) hn))
  have hpoint (x : M) : |U x| ≤ V x := by
    have he : U x = w x - τ * R x - f x + n := by
      dsimp only [U, w, perelmanDifferentialBracket, L, q, R, n]
      ring
    have h1 := abs_sub (w x) (τ * R x)
    have h2 := abs_sub (w x - τ * R x) (f x)
    have h3 := abs_add_le (w x - τ * R x - f x) n
    rw [abs_of_nonneg hn] at h3
    rw [he]
    change |w x - τ * R x - f x + n| ≤ |w x| + |τ * R x| + |f x| + n
    linarith only [h1, h2, h3]
  have hUB : (∫ x, ρ x * |U x| ∂μ) ≤ B :=
    integral_mono (hi (hρ.mul hU.abs)) (hi (hρ.mul hV))
      (fun x => mul_le_mul_of_nonneg_left (hpoint x) (hρpos x))
  have hsigned := integral_mono (hi (hρ.mul hU)) (hi (hρ.mul hU.abs))
    (fun x => mul_le_mul_of_nonneg_left (le_abs_self (U x)) (hρpos x))
  have htrace := integral_density_exp_laplacian_potential g (Module.finrank ℝ E) hτ hu hpos α
  change (∫ x, ρ x * L x ∂μ) = (1 - α) * Q at htrace
  have hUid : (∫ x, ρ x * U x ∂μ) = (1 - 2 * α) * τ * Q := by
    have hpoint' (x : M) : ρ x * U x = τ * (2 * (ρ x * L x) - ρ x * q x) := by
      dsimp only [U]
      ring
    simp_rw [hpoint']
    erw [integral_const_mul,
      integral_sub ((hi (hρ.mul hL)).const_mul 2) (hi (hρ.mul hq)),
      integral_const_mul, htrace]
    change τ * (2 * ((1 - α) * Q) - Q) = _
    ring
  change (∫ x, ρ x * U x ∂μ) ≤ ∫ x, ρ x * |U x| ∂μ at hsigned
  rw [hUid] at hsigned
  have hslack := mul_nonneg (show 0 ≤ 1 / 2 - 2 * α by linarith only [hα])
    (mul_nonneg hτ.le hQpos)
  have hQ : τ * Q ≤ 2 * B := by nlinarith only [hsigned, hUB, hslack]
  have hLp (x : M) : τ * |L x| ≤ |U x| / 2 + τ * q x / 2 := by
    have he : τ * L x = U x / 2 + τ * q x / 2 := by dsimp only [U]; ring
    have habs := abs_add_le (U x / 2) (τ * q x / 2)
    rw [← he, abs_mul, abs_of_pos hτ, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (div_nonneg (mul_nonneg hτ.le (hqpos x)) (by norm_num))] at habs
    exact habs
  have hLbound := integral_mono (hi (hρ.mul (continuous_const.mul hL.abs)))
    (((hi (hρ.mul hU.abs)).const_mul (1 / 2)).add
      ((hi (hρ.mul hq)).const_mul (τ / 2))) (fun x => by
      have hh := mul_le_mul_of_nonneg_left (hLp x) (hρpos x)
      change ρ x * (τ * |L x|) ≤ (1 / 2) * (ρ x * |U x|) + (τ / 2) * (ρ x * q x)
      nlinarith only [hh])
  erw [integral_add ((hi (hρ.mul hU.abs)).const_mul (1 / 2))
      ((hi (hρ.mul hq)).const_mul (τ / 2)), integral_const_mul, integral_const_mul] at hLbound
  have hsplit : (∫ x, ρ x * (τ * |L x| + τ * q x) ∂μ) =
      (∫ x, ρ x * (τ * |L x|) ∂μ) + τ * Q := by
    simp_rw [mul_add, show ∀ x, ρ x * (τ * q x) = τ * (ρ x * q x) by intro x; ring]
    erw [integral_add (hi (hρ.mul (continuous_const.mul hL.abs))) ((hi (hρ.mul hq)).const_mul τ),
      integral_const_mul]
    rfl
  change (∫ x, ρ x * (τ * |L x| + τ * q x) ∂μ) ≤ 4 * B
  rw [hsplit]
  change (∫ x, ρ x * (τ * |L x|) ∂μ) ≤
    (1 / 2) * (∫ x, ρ x * |U x| ∂μ) + (τ / 2) * Q at hLbound
  nlinarith only [hLbound, hUB, hQ, hBpos]

end DifferentialGeometry.PDE.RicciFlow.Entropy
