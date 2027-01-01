/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.SpecialFunctions.CriticalEnergyCutoff
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! Integrable pointwise domination for the actual smooth critical-energy tests. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem weighted_metric_young
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x)
    {q : ℝ} (hq : 0 < q) :
    2 * |g.inner x v w| / q ≤ q * g.inner x v v + g.inner x w w / q ^ 3 := by
  have hA := metric_inner_self_nonneg g x v
  have hB := metric_inner_self_nonneg g x w
  have hcs := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x v w
  have hs := sq_nonneg (q ^ 2 * Real.sqrt (g.inner x v v) - Real.sqrt (g.inner x w w))
  have ha := Real.sq_sqrt hA
  have hb := Real.sq_sqrt hB
  have ha' := congrArg (fun t : ℝ => q ^ 4 * t) ha
  have h1 := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * q ^ 2 by positivity)
  have h2 : 2 * q ^ 2 * |g.inner x v w| ≤ q ^ 4 * g.inner x v v + g.inner x w w := by
    nlinarith only [hs, ha', hb, h1]
  have hq3 : 0 < q ^ 3 := pow_pos hq 3
  convert (div_le_div_of_nonneg_right h2 hq3.le) using 1 <;> field_simp [hq.ne']

/-- The actual Laplacian of a compact smooth energy cutoff admits a bound
independent of its small scale. The weights are zero at zero energy. -/
theorem abs_sqrt_mul_laplacian_energy_cutoff_le
    (g : SmoothRiemannianMetric I M) {e φ : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ x, 0 ≤ e x)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) {ε : ℝ} (hε : 0 < ε) (x : M) :
    let q := Real.sqrt (e x)
    let D := CutoffProfile.derivBound
    |q * laplacian (LeviCivita g) g
      (fun y => φ y * CutoffProfile.value (e y / ε)) x| ≤
      q * |laplacian (LeviCivita g) g φ x| +
      2 * D * |φ x| * (|laplacian (LeviCivita g) g e x| / q) +
      4 * D * |φ x| * (normGradSqFun g e x / q ^ 3) +
      2 * D * (q * normGradSqFun g φ x + normGradSqFun g e x / q ^ 3) := by
  let q := Real.sqrt (e x)
  let D := CutoffProfile.derivBound
  let θ := fun t => CutoffProfile.value (t / ε)
  let χ := fun y => θ (e y)
  have hD : 0 ≤ D := CutoffProfile.derivBound_nonneg
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hegrad := normGradSqFun_nonneg g e x
  have hφgrad := normGradSqFun_nonneg g φ x
  dsimp only
  change |q * laplacian (LeviCivita g) g (fun y => φ y * χ y) x| ≤
    q * |laplacian (LeviCivita g) g φ x| +
    2 * D * |φ x| * (|laplacian (LeviCivita g) g e x| / q) +
    4 * D * |φ x| * (normGradSqFun g e x / q ^ 3) +
    2 * D * (q * normGradSqFun g φ x + normGradSqFun g e x / q ^ 3)
  by_cases hq : q = 0
  · simp only [hq, zero_mul, div_zero, zero_pow (by decide : 3 ≠ 0), mul_zero,
      add_zero, abs_zero, le_refl]
  have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
  have hθ : ContDiff ℝ ∞ θ := CutoffProfile.contDiff.comp (contDiff_id.div_const ε)
  have hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ := hθ.contMDiff.comp he
  have hθd := hθ.differentiable (by simp)
  have hθdd : Differentiable ℝ (deriv θ) :=
    ((hθ.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).deriv' (n := 1)).differentiable (by simp)
  have hχlap := laplacian_comp_at (LeviCivita g) g hθd (hθdd (e x))
    (Eventually.of_forall (he.mdifferentiable (by simp)))
    ((gradientFun_contMDiffAt g he.contMDiffAt).mdifferentiableAt (by simp))
  have hχgrad := gradientFun_comp g (hθd (e x)) (he.mdifferentiable (by simp) x)
  have hm := laplacian_mul_at (LeviCivita g) g
    (Eventually.of_forall (hφ.mdifferentiable (by simp)))
    (Eventually.of_forall (hχ.mdifferentiable (by simp)))
    ((gradientFun_contMDiffAt g hφ.contMDiffAt).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt g hχ.contMDiffAt).mdifferentiableAt (by simp)) (x := x)
  have hd := sqrt_mul_abs_scaled_cutoff_derivatives_le (he0 x) hε
  change q * |deriv θ (e x)| ≤ 2 * D / q ∧
    q * |deriv (deriv θ) (e x)| ≤ 4 * D / q ^ 3 at hd
  have hχbound : q * |laplacian (LeviCivita g) g χ x| ≤
      2 * D * (|laplacian (LeviCivita g) g e x| / q) +
      4 * D * (normGradSqFun g e x / q ^ 3) := by
    change laplacian (LeviCivita g) g χ x = _ at hχlap
    rw [hχlap]
    change q * |deriv θ (e x) * laplacian (LeviCivita g) g e x +
      deriv (deriv θ) (e x) * normGradSqFun g e x| ≤ _
    have ht := mul_le_mul_of_nonneg_left (abs_add_le
      (deriv θ (e x) * laplacian (LeviCivita g) g e x)
      (deriv (deriv θ) (e x) * normGradSqFun g e x)) hq0
    simp only [abs_mul, abs_of_nonneg hegrad] at ht
    have h1 := mul_le_mul_of_nonneg_right hd.1 (abs_nonneg (laplacian (LeviCivita g) g e x))
    have h2 := mul_le_mul_of_nonneg_right hd.2 hegrad
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    nlinarith only [ht, h1, h2]
  have hcross : 2 * q * |deriv θ (e x)| *
      |g.inner x (gradientFun g φ x) (gradientFun g e x)| ≤
      2 * D * (q * normGradSqFun g φ x + normGradSqFun g e x / q ^ 3) := by
    have h1 := mul_le_mul_of_nonneg_right hd.1
      (show 0 ≤ 2 * |g.inner x (gradientFun g φ x) (gradientFun g e x)| by positivity)
    have h2 := mul_le_mul_of_nonneg_left
      (weighted_metric_young g x (gradientFun g φ x) (gradientFun g e x) hqpos)
      (show 0 ≤ 2 * D by positivity)
    change 2 * D * (2 * |g.inner x (gradientFun g φ x) (gradientFun g e x)| / q) ≤
      2 * D * (q * normGradSqFun g φ x + normGradSqFun g e x / q ^ 3) at h2
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    nlinarith only [h1, h2]
  have hχ01 : χ x ∈ Icc (0 : ℝ) 1 := CutoffProfile.mem_Icc (e x / ε)
  have hlast := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hχ01.2
    (abs_nonneg (laplacian (LeviCivita g) g φ x))) hq0
  have hfirst := mul_le_mul_of_nonneg_left hχbound (abs_nonneg (φ x))
  change laplacian (LeviCivita g) g (fun y => φ y * χ y) x = _ at hm
  rw [show gradientFun g χ x = deriv θ (e x) • gradientFun g e x from hχgrad,
    map_smul, smul_eq_mul] at hm
  rw [hm, abs_mul, abs_of_nonneg hq0]
  have ht := mul_le_mul_of_nonneg_left (abs_add_three
    (φ x * laplacian (LeviCivita g) g χ x)
    (χ x * laplacian (LeviCivita g) g φ x)
    (2 * (deriv θ (e x) * g.inner x (gradientFun g φ x) (gradientFun g e x)))) hq0
  simp only [abs_mul, abs_of_nonneg hχ01.1, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at ht
  change q * |φ x * laplacian (LeviCivita g) g χ x +
    χ x * laplacian (LeviCivita g) g φ x +
    2 * (deriv θ (e x) * g.inner x (gradientFun g φ x) (gradientFun g e x))| ≤ _ at ht
  change q * (χ x * |laplacian (LeviCivita g) g φ x|) ≤ _ at hlast
  nlinarith only [ht, hfirst, hlast, hcross]

end DifferentialGeometry
