/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DistanceExpansionEvolution
import RicciFlow.Bamler.Structure.DistanceExpansionBounds
import RicciFlow.Bamler.Variance.KernelOverlap
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DifferentialBracket

/-! # The heat-test expectation has a controlled negative derivative -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- After the exact density swap, a second-kernel upper bound controls
the negative derivative entirely by errors measured under the first
kernel. All spatial integrability is derived from the actual geometry. -/
theorem deriv_integral_selfsimilarHeatTest_ge
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s t T₀ T₁ A B W m κ V : ℝ} (hflow : Ioo a T₀ ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hat : a < t) (ht₀ : t < T₀) (h₀b : T₀ ≤ b) (ht₁ : t < T₁) (h₁b : T₁ ≤ b)
    (hm : 0 < m) (hmσ : m ≤ t - s)
    (h₁ : 1 ≤ (T₀ - t) / (t - s)) (hA : (T₀ - t) / (t - s) ≤ A)
    (hB : 0 ≤ B) (hW : W ≤ 0) (hκ : 0 ≤ κ) (p q : M)
    (hf : ∀ x, -B ≤ kernelPotential S.base.metric K t T₀ p x)
    (hR : ∀ x, -κ ≤ metricScalarAt (S.base.metric t) x)
    (hV : ∀ x, K q T₁ x t ≤ V) :
    let f := kernelPotential S.base.metric K t T₀ p
    let τ := T₀ - t
    (-selfsimilarHeatTestConstant (Module.finrank ℝ E) A B * V *
      (∫ x, |perelmanDifferentialBracket (S.base.metric t) τ f x - W| / m +
        (A / m) * |-τ * (normGradSqFun (S.base.metric t) f x + metricScalarAt (S.base.metric t) x) +
          f x - W| + κ * A ^ 2 ∂conjugateKernelMeasure S.base.metric K T₀ p t) ≤
      deriv (fun r => ∫ x, selfsimilarHeatTest S.base.metric K T₀ s p W r x
        ∂conjugateKernelMeasure S.base.metric K T₁ q r) t) := by
  let g := S.base.metric
  let f := kernelPotential g K t T₀ p
  let τ := T₀ - t
  let σ := t - s
  let C := selfsimilarHeatTestConstant (Module.finrank ℝ E) A B
  let v := fun x => perelmanDifferentialBracket (g t) τ f x - W
  let w := fun x => -τ * (normGradSqFun (g t) f x + metricScalarAt (g t) x) + f x - W
  let F := fun x => |v x| / m + (A / m) * |w x| + κ * A ^ 2
  let u := selfsimilarHeatTest g K T₀ s p W t
  let H := fun x => (v x / σ + τ * w x / σ ^ 2 + τ ^ 2 * metricScalarAt (g t) x / σ ^ 2) * u x
  let ν₀ := conjugateKernelMeasure g K T₀ p t
  let ν₁ := conjugateKernelMeasure g K T₁ q t
  let : IsProbabilityMeasure ν₀ := hK.isProbabilityMeasure_conjugate hat.le ht₀.le h₀b p
  let : IsProbabilityMeasure ν₁ := hK.isProbabilityMeasure_conjugate hat.le ht₁.le h₁b q
  have hst : s < t := sub_pos.mp (hm.trans_le hmσ)
  have hA0 : 0 ≤ A := (zero_le_one.trans h₁).trans hA
  have hC : 0 ≤ C := (selfsimilarHeatTestConstant_pos _ (zero_lt_one.trans_le (h₁.trans hA))).le
  have hfc := (kernelPotential_contMDiff hK hat.le ht₀ h₀b p)
  have hvc : Continuous v := (perelmanDifferentialBracket_contMDiff (g t) τ hfc).continuous.sub
    continuous_const
  have hRc := (metricScalar_smooth (g t)).continuous
  have hwc : Continuous w :=
    ((continuous_const.mul ((normGradSqFun_contMDiff (g t) hfc).continuous.add hRc)).add
      hfc.continuous).sub continuous_const
  have hFc : Continuous F :=
    ((hvc.abs.div_const m).add (continuous_const.mul hwc.abs)).add continuous_const
  have hu := (selfsimilarHeatTest_contMDiff hK hat.le ht₀ h₀b p W (s := s)).continuous
  have hHc : Continuous H :=
    (((hvc.div_const σ).add ((continuous_const.mul hwc).div_const (σ ^ 2))).add
      ((continuous_const.mul hRc).div_const (σ ^ 2))).mul hu
  have hK₀c : Continuous (fun x => K p T₀ x t) :=
    (hK.smooth.contMDiff_spatial hat.le ht₀ h₀b).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hK₁c : Continuous (fun x => K q T₁ x t) :=
    (hK.smooth.contMDiff_spatial hat.le ht₁ h₁b).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hi₀ {v : M → ℝ} (hv : Continuous v) : Integrable v ν₀ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₁ {v : M → ℝ} (hv : Continuous v) : Integrable v ν₁ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF0 (x : M) : 0 ≤ F x := by dsimp only [F]; positivity
  have hd := integral_selfsimilarHeatTest_hasDerivAt S hS hflow hg hK
    hat hst ht₀ h₀b ht₁ h₁b p q W
  change HasDerivAt _ (∫ x, H x ∂ν₁) t at hd
  dsimp only
  rw [hd.deriv]
  change -C * V * (∫ x, F x ∂ν₀) ≤ ∫ x, H x ∂ν₁
  calc
    _ = ∫ x, -C * (F x * V) ∂ν₀ := by
      simp only [integral_const_mul, integral_mul_const]
      ring
    _ ≤ ∫ x, -C * (F x * K q T₁ x t) ∂ν₀ := by
      apply integral_mono (hi₀ (continuous_const.mul (hFc.mul continuous_const)))
        (hi₀ (continuous_const.mul (hFc.mul hK₁c)))
      intro x
      exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left (hV x) (hF0 x))
        (neg_nonpos.mpr hC)
    _ = ∫ x, -C * F x * K p T₀ x t ∂ν₁ := by
      have he := hK.integral_mul_kernel_swap hat.le ht₀ h₀b ht₁ h₁b p q (fun x => -C * F x)
      rw [he]
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ ≤ ∫ x, H x ∂ν₁ := by
      apply integral_mono (hi₁ ((continuous_const.mul hFc).mul hK₀c)) (hi₁ hHc)
      intro x
      have hh := selfsimilarHeatTest_heat_ge S hS hflow hg hK ⟨hat, ht₀⟩ h₀b
        hm hmσ h₁ hA hB hW hκ p x hf (hR x)
      rw [selfsimilarHeatTest_heat_eq S hS hflow hg hK ⟨hat, ht₀⟩ h₀b hst p x W] at hh
      exact hh

end RicciFlow.Bamler.Structure
