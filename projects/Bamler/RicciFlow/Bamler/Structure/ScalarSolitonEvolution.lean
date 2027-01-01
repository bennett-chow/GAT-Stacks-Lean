/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityScalarSolitonBound
import RicciFlow.Analysis.Inequalities.ExponentialAbs
import RicciFlow.Bamler.Structure.WeightedScalarEvolution
import RicciFlow.Bamler.Entropy.PointedSolitonDefect

/-! # One-sided evolution of the actual scalar-curvature expectation -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The physical-time derivative of the actual `τR` expectation. -/
theorem integral_kernel_tau_scalar_hasDerivAt
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p : M) :
    HasDerivAt (fun s => ∫ x, (T - s) * metricScalarAt (S.base.metric s) x
      ∂conjugateKernelMeasure S.base.metric K T p s)
      (∫ x, 2 * (T - t) * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) -
        metricScalarAt (S.base.metric t) x ∂conjugateKernelMeasure S.base.metric K T p t) t := by
  have hh := integral_exp_kernelPotential_tau_scalar_hasDerivAt S hS hflow hg hK ht hTb p 0
  simpa only [zero_mul, zero_div, Real.exp_zero, mul_one, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    sub_self, sub_zero, add_zero, zero_sub, neg_mul, one_mul, neg_add_eq_sub] using hh

/-- A potential lower bound controls the one-sided scalar derivative by
curvature energy and the two actual soliton errors. The anchor and positive
Young coefficient are arbitrary. No entropy or selfsimilarity is assumed. -/
theorem deriv_integral_kernel_tau_scalar_ge_young
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T α β B : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p : M)
    (hα : 0 < α) (hβ : 0 < β) (hB : 0 ≤ B)
    (hflower : ∀ x, -B ≤ kernelPotential S.base.metric K t T p x) (W : ℝ) :
    let f := kernelPotential S.base.metric K t T p
    let n : ℝ := Module.finrank ℝ E
    let κ := (B + |n / 2 + W| + α⁻¹) * Real.exp (α * B)
    (-β * (∫ x, (T - t) * (normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) +
        (1 + 2 * n) * (normGradSqFun (S.base.metric t) f x) ^ 2 +
        2 * n ^ 2 * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) f x))
        ∂conjugateKernelMeasure S.base.metric K T p t) -
      (3 / β) * (∫ x, (T - t) * kernelSolitonDefectSq S.base.metric K t T p x
        ∂conjugateKernelMeasure S.base.metric K T p t) -
      (κ / (T - t)) * (∫ x, |(T - t) *
        (laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) f x -
          normGradSqFun (S.base.metric t) f x) + f x - n / 2 - W| * Real.exp (α * f x)
        ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      deriv (fun s => ∫ x, (T - s) * metricScalarAt (S.base.metric s) x
        ∂conjugateKernelMeasure S.base.metric K T p s) t) := by
  let g := S.base.metric t
  let τ := T - t
  let f := kernelPotential S.base.metric K t T p
  let n : ℝ := Module.finrank ℝ E
  let ν := conjugateKernelMeasure S.base.metric K T p t
  let κ := (B + |n / 2 + W| + α⁻¹) * Real.exp (α * B)
  let A := fun x => τ * (normSq0S g x 2 (metricRicciAt g x) +
    (1 + 2 * n) * (normGradSqFun g f x) ^ 2 + 2 * n ^ 2 * normSq0S g x 2 (hessTensorAt g f x))
  let D := fun x => τ * kernelSolitonDefectSq S.base.metric K t T p x
  let C := fun x => τ * (laplacian (LeviCivita g) g f x - normGradSqFun g f x) + f x - n / 2 - W
  let F := fun x => |C x| * Real.exp (α * f x)
  let G := fun x => |C x| * |f x - n / 2 - W| / τ
  have hτ : 0 < τ := sub_pos.mpr ht.2
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate ht.1.le ht.2.le hTb p
  have hf := kernelPotential_contMDiff hK ht.1.le ht.2 hTb p
  have hu : ContMDiff I 𝓘(ℝ) ∞ (fun x => K p T x t) :=
    (hK.smooth.contMDiff_spatial ht.1.le ht.2 hTb).comp (contMDiff_const.prodMk contMDiff_id)
  have hq := (normGradSqFun_contMDiff g hf).continuous
  have hH := (normSq_hessTensorAt_contMDiff g hf).continuous
  have hR := (Tensor.RSTensor.normSq0S_smooth g (metricRicci g)).continuous
  have hAc : Continuous A := continuous_const.mul
    ((hR.add (continuous_const.mul (hq.pow 2))).add (continuous_const.mul hH))
  have hDc : Continuous D := continuous_const.mul
    (normSq_ricciHessian_shift_contMDiff g hf (1 / (2 * τ))).continuous
  have hCc : Continuous C :=
    (((continuous_const.mul ((contMDiff_laplacian_leviCivita g hf).continuous.sub hq)).add
      hf.continuous).sub continuous_const).sub continuous_const
  have hFc : Continuous F :=
    hCc.abs.mul (Real.continuous_exp.comp (continuous_const.mul hf.continuous))
  have hGc : Continuous G :=
    (hCc.abs.mul ((hf.continuous.sub continuous_const).sub continuous_const).abs).div_const τ
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v ν :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (x : M) : G x ≤ (κ / τ) * F x := by
    have hh := Real.abs_sub_le_mul_exp_of_lower_bound hB hα (hflower x) (n / 2 + W)
    have hh' := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (abs_nonneg (C x))) hτ.le
    calc
      G x = |C x| * |kernelPotential S.base.metric K t T p x - (n / 2 + W)| / τ := by
        simp only [G, f, sub_sub]
      _ ≤ _ := hh'
      _ = (κ / τ) * F x := by dsimp only [κ, F, f]; ring
  have hGF : (∫ x, G x ∂ν) ≤ (κ / τ) * ∫ x, F x ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono (hi hGc) ((hi hFc).const_mul _) hpoint
  have he := integral_density_scalar_source_ge_young g (Module.finrank ℝ E) hτ hβ
    hu (hK.positive t T ht.1.le ht.2 hTb p) W
  dsimp only at he
  rw [perelmanPotential_eq_kernelPotential hK ht.1.le ht.2 hTb p] at he
  have hbound : (∫ x, -β * A x - (3 / β) * D x - G x ∂ν) ≤
      ∫ x, 2 * τ * normSq0S g x 2 (metricRicciAt g x) - metricScalarAt g x ∂ν := by
    dsimp only [ν]
    rw [conjugateKernelMeasure_of_lt S.base.metric K ht.2]
    simp_rw [integral_withDensity_eq_integral_toReal_smul
      hu.continuous.measurable.ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_ofReal (hK.positive t T ht.1.le ht.2 hTb p _).le, smul_eq_mul]
    convert he using 1
    · apply integral_congr_ae
      filter_upwards with x
      dsimp only [A, D, G, C, kernelSolitonDefectSq, f, τ, n, g, sliceVolume]
      ring
    · rfl
  have hsplit : (∫ x, -β * A x - (3 / β) * D x - G x ∂ν) =
      -β * (∫ x, A x ∂ν) - (3 / β) * (∫ x, D x ∂ν) - ∫ x, G x ∂ν := by
    erw [integral_sub (((hi hAc).const_mul (-β)).sub ((hi hDc).const_mul (3 / β))) (hi hGc),
      integral_sub ((hi hAc).const_mul (-β)) ((hi hDc).const_mul (3 / β))]
    simp only [integral_const_mul]
  rw [hsplit] at hbound
  dsimp only
  rw [(integral_kernel_tau_scalar_hasDerivAt S hS hflow hg hK ht hTb p).deriv]
  change -β * (∫ x, A x ∂ν) - (3 / β) * (∫ x, D x ∂ν) - (κ / τ) * (∫ x, F x ∂ν) ≤ _
  linarith only [hGF, hbound]

end RicciFlow.Bamler.Structure
