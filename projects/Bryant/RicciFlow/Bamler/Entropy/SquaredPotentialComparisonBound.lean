/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.SquaredPotentialComparison

/-! # The absolute error in the squared-test potential comparison -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact comparison identity bounds the approximate twice-mean error
by the actual bracket, normalized trace and test-Laplacian products.
The anchor is arbitrary and no evolution or selfsimilarity is assumed. -/
theorem abs_integral_sq_kernelPotential_sub_twice_gradient_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (p : M) (W : ℝ) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    let ν := conjugateKernelMeasure g K T p s
    let f := kernelPotential g K s T p
    let τ := T - s
    |(∫ x, τ⁻¹ * u x ^ 2 * (f x - ((Module.finrank ℝ E : ℝ) / 2 + W)) ∂ν) -
      2 * (∫ x, normGradSqFun (g s) u x ∂ν)| ≤
    τ⁻¹ * ((∫ x, u x ^ 2 * |perelmanDifferentialBracket (g s) τ f x - W| ∂ν) +
      ∫ x, u x ^ 2 * |kernelSolitonTrace g K s T p x| ∂ν) +
      2 * ∫ x, |u x * laplacian (LeviCivita (g s)) (g s) u x| ∂ν := by
  dsimp only
  let ν := conjugateKernelMeasure g K T p s
  let f := kernelPotential g K s T p
  let τ := T - s
  let A := fun x => perelmanDifferentialBracket (g s) τ f x - W
  let B := kernelSolitonTrace g K s T p
  let l := laplacian (LeviCivita (g s)) (g s) u
  let e := fun x => τ⁻¹ * u x ^ 2 * (A x - B x) + 2 * u x * l x
  let U := fun x => u x ^ 2 * |A x|
  let V := fun x => u x ^ 2 * |B x|
  let P := fun x => |u x * l x|
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hsT.le hTb p
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := kernelPotential_contMDiff hK has hsT hTb p
  have hAc : Continuous A :=
    (perelmanDifferentialBracket_contMDiff (g s) τ hf).continuous.sub continuous_const
  have hBc : Continuous B :=
    (continuous_const.mul ((metricScalar_smooth (g s)).continuous.add
      (contMDiff_laplacian_leviCivita (g s) hf).continuous)).sub continuous_const
  have hlc : Continuous l := (contMDiff_laplacian_leviCivita (g s) hu).continuous
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v ν :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hUi : Integrable U ν := hi ((hu.continuous.pow 2).mul hAc.abs)
  have hVi : Integrable V ν := hi ((hu.continuous.pow 2).mul hBc.abs)
  have hPi : Integrable P ν := hi (hu.continuous.mul hlc).abs
  have hei : Integrable (fun x => |e x|) ν :=
    hi ((((continuous_const.mul (hu.continuous.pow 2)).mul (hAc.sub hBc)).add
      ((continuous_const.mul hu.continuous).mul hlc)).abs)
  have hp (x : M) : |e x| ≤ τ⁻¹ * (U x + V x) + 2 * P x := by
    have hτ : 0 ≤ τ⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hsT.le)
    have hab : |A x - B x| ≤ |A x| + |B x| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (A x) (-B x)
    have hm := mul_le_mul_of_nonneg_left hab (mul_nonneg hτ (sq_nonneg (u x)))
    have hh := abs_add_le (τ⁻¹ * u x ^ 2 * (A x - B x)) (2 * u x * l x)
    simp only [abs_mul, abs_of_nonneg hτ, abs_sq,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
    dsimp only [e, U, V, P]
    rw [abs_mul]
    nlinarith only [hh, hm]
  have hsum : Integrable (fun x => U x + V x) ν := hUi.add hVi
  have hm := integral_mono hei ((hsum.const_mul τ⁻¹).add (hPi.const_mul 2)) hp
  dsimp only [Pi.add_apply] at hm
  rw [integral_add (hsum.const_mul τ⁻¹) (hPi.const_mul 2), integral_const_mul,
    integral_const_mul, integral_add hUi hVi] at hm
  rw [integral_sq_kernelPotential_sub_twice_gradient hK has hsT hTb p W hu]
  exact abs_integral_le_integral_abs.trans hm

end RicciFlow.Bamler.Entropy
