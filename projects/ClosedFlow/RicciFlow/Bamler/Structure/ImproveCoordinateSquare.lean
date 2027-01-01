/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ImproveCoordinateTruncation
import RicciFlow.Analysis.Heat.Evolving.SpacetimePoincare

/-! # The square truncation error

Bamler III, proof of Claim 12.14, the first part of `eq_ynabynaby_eH16`. With
`w = u - φ ∘ u` and `|w| ≤ ψ(u) |u|`, the mean of `w` at every time is at most its
spacetime average plus its heat residual, and the spacetime average is bounded by
`(λ ∫∫ ψ(u) + λ⁻¹ ∫∫ u²) / 2`. The spacetime Poincaré inequality then bounds `∫∫ w²`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The spacetime square of the truncation error. -/
theorem integral_truncation_sq_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d t₀ δb A Aw Rw l : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s < d) (hdb : d < b) (x : M)
    (hSR : ∀ q ∈ Ioo s b, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (ht₀ : t₀ ∈ Icc s d) (hmean : (∫ z, u t₀ z ∂conjugateKernelMeasure g K b x t₀) = 0)
    (hres : (∫ t in s..d, ∫ z,
      |derivWithin (fun q => u q z) (Icc s d) t -
        laplacian (LeviCivita (g t)) (g t) (u t) z| ∂conjugateKernelMeasure g K b x t) ≤ δb)
    (hdef : (∫ t in s..d, ∫ z, |normGradSqFun (g t) (u t) z - 1|
      ∂conjugateKernelMeasure g K b x t) ≤ δb)
    {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψc : Continuous ψ)
    (hψ0 : ∀ r, 0 ≤ ψ r) (hψ1 : ∀ r, ψ r ≤ 1) (hφψ : ∀ r, |r - φ r| ≤ ψ r * |r|)
    (hA : (∫ t in s..d, ∫ z, ψ (u t z) ∂conjugateKernelMeasure g K b x t) ≤ A)
    (hRw : (∫ t in s..d, ∫ z,
      |derivWithin (fun q => u q z - φ (u q z)) (Icc s d) t -
        laplacian (LeviCivita (g t)) (g t) (fun w => u t w - φ (u t w)) z|
      ∂conjugateKernelMeasure g K b x t) ≤ Rw)
    (hGw : (∫ t in s..d, ∫ z, normGradSqFun (g t) (fun w => u t w - φ (u t w)) z
      ∂conjugateKernelMeasure g K b x t) ≤ Aw) (hl : 0 < l) :
    (∫ t in s..d, ∫ z, (u t z - φ (u t z)) ^ 2 ∂conjugateKernelMeasure g K b x t) ≤
      2 * (b - s) * Aw + (d - s) *
        (((l * A + (2 * (b - s) * (d - s + δb) + (d - s) * δb ^ 2) / l) / 2) / (d - s) +
          Rw) ^ 2 := by
  let ν := fun t => conjugateKernelMeasure g K b x t
  let B := 2 * (b - s) * (d - s + δb) + (d - s) * δb ^ 2
  let w := fun t z => u t z - φ (u t z)
  have htime : Icc s d ⊆ Icc a b := fun t ht => ⟨has.trans ht.1, ht.2.trans hdb.le⟩
  have hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ) :=
    hu.sub (hφ.contMDiff.comp_contMDiffOn hu)
  have hlen : 0 < d - s := sub_pos.mpr hsd
  -- The square moment of `u`.
  have hB : (∫ t in s..d, ∫ z, u t z ^ 2 ∂ν t) ≤ B := by
    have hh := centered_spacetime_square_le_of_errors hK hg has hdb le_rfl ht₀
      (fun q hq => hSR q hq) x u hu hres hdef
    dsimp only at hh
    rw [hmean] at hh
    simpa only [sub_zero] using hh
  -- The spacetime average of `|w|`.
  have habs : (∫ t in s..d, ∫ z, |w t z| ∂ν t) ≤ (l * A + B / l) / 2 := by
    have hc1 : ContinuousOn (Function.uncurry fun t z => l * ψ (u t z)) (Icc s d ×ˢ univ) :=
      (hψc.comp_continuousOn hu.continuousOn).const_mul l
    have hc2 : ContinuousOn (Function.uncurry fun t z => l⁻¹ * u t z ^ 2)
        (Icc s d ×ˢ univ) :=
      (hu.continuousOn.pow 2).const_mul l⁻¹
    have hh := moving_integral_le_const_mul_add hK hg has hsd.le hdb le_rfl x
      (fun t z => |w t z|) (fun t z => l * ψ (u t z)) (fun t z => l⁻¹ * u t z ^ 2)
      hw.continuousOn.abs hc1 hc2 (1 / 2) (fun t _ z => by
        have h1 := hφψ (u t z)
        have h2 := hψ0 (u t z)
        have h3 := hψ1 (u t z)
        have h4 : 2 * (ψ (u t z) * |u t z|) ≤ l * ψ (u t z) + l⁻¹ * u t z ^ 2 := by
          have hsq : 0 ≤ (l * ψ (u t z) - |u t z|) ^ 2 := sq_nonneg _
          have hu2 : |u t z| ^ 2 = u t z ^ 2 := sq_abs _
          have hψ2 : ψ (u t z) ^ 2 ≤ ψ (u t z) := by nlinarith only [h2, h3]
          rw [← hu2]
          have hl2 := mul_le_mul_of_nonneg_left hψ2 (sq_nonneg l)
          have hR : l * (l * ψ (u t z) + l⁻¹ * |u t z| ^ 2) =
              l ^ 2 * ψ (u t z) + |u t z| ^ 2 := by
            field_simp
          have key : l * (2 * (ψ (u t z) * |u t z|)) ≤
              l * (l * ψ (u t z) + l⁻¹ * |u t z| ^ 2) := by
            rw [hR]
            nlinarith only [hsq, hl2]
          exact le_of_mul_le_mul_left key hl
        change |u t z - φ (u t z)| ≤ 1 / 2 * (l * ψ (u t z) + l⁻¹ * u t z ^ 2)
        linarith only [h1, h4])
    simp only [integral_const_mul, intervalIntegral.integral_const_mul] at hh
    have hlB := mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hl.le)
    have hlA := mul_le_mul_of_nonneg_left hA hl.le
    rw [div_eq_inv_mul B l]
    linarith only [hh, hlB, hlA]
  -- The mean of `w` at every time.
  have hmeanw : ∀ t ∈ Icc s d, |∫ z, w t z ∂ν t| ≤
      ((l * A + B / l) / 2) / (d - s) + Rw := by
    intro t ht
    have hpt : ∀ t' ∈ Icc s d, |∫ z, w t z ∂ν t| ≤ (∫ z, |w t' z| ∂ν t') + Rw := by
      intro t' ht'
      have hh := abs_conjugate_integral_sub_le_heat_residual hK hg has hdb le_rfl x w hw ht ht'
      dsimp only at hh
      have hle : |∫ z, w t' z ∂ν t'| ≤ ∫ z, |w t' z| ∂ν t' := abs_integral_le_integral_abs
      have htri := abs_sub_abs_le_abs_sub (∫ z, w t z ∂ν t) (∫ z, w t' z ∂ν t')
      linarith only [hh, hle, htri, hRw]
    have hfc : ContinuousOn (fun t' => ∫ z, |w t' z| ∂ν t') (Icc s d) :=
      hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans hdb)) le_rfl x
        htime _ hw.continuousOn.abs
    have hmono := intervalIntegral.integral_mono_on hsd.le
      (intervalIntegrable_const (μ := volume))
      ((hfc.intervalIntegrable_of_Icc hsd.le).add (intervalIntegrable_const (μ := volume))) hpt
    rw [intervalIntegral.integral_add (hfc.intervalIntegrable_of_Icc hsd.le)
      intervalIntegrable_const, intervalIntegral.integral_const,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hmono
    rw [div_add' _ _ _ hlen.ne', le_div_iff₀ hlen]
    nlinarith only [hmono, habs]
  exact integral_sq_le_of_gradient_energy_and_mean_bound hK hg has hsd.le hdb le_rfl hSR x w hw
    hmeanw hGw

end RicciFlow.Bamler.Structure
