/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedPerelmanEvolution
import RicciFlow.Bamler.Structure.WeightedScalarEvolution
import RicciFlow.Bamler.Entropy.PointedHarnack
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.WeightedEnergyCoercivity

/-!
# The actual kernel's weighted energy evolution and coercivity

The energy is the single expectation of `(w + τR) exp(αf)` in Bamler III
`Prop_improved_L2`. The exact derivative and coercive inequality use the
same supplied kernel, canonical potential, evolving metric and measure.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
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

/-- Exact derivative of the actual kernel's combined weighted energy.
All real exponents are allowed; the time lies strictly before the pole. -/
theorem integral_exp_kernelPotential_energy_hasDerivAt
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p : M) (α : ℝ) :
    let f := fun r => kernelPotential S.base.metric K r T p
    let w := fun r => perelmanDifferentialBracket (S.base.metric r) (T - r) (f r)
    let R := fun r => metricScalarAt (S.base.metric r)
    let n : ℝ := Module.finrank ℝ E
    HasDerivAt (fun r => ∫ x, (w r x + (T - r) * R r x) * Real.exp (α * f r x)
      ∂conjugateKernelMeasure S.base.metric K T p r)
      (∫ x, ((α * (-w t x / (T - t) + f t x / (T - t) - n / (2 * (T - t))) -
        α ^ 2 * normGradSqFun (S.base.metric t) (f t) x) * w t x +
        2 * (T - t) * kernelSolitonDefectSq S.base.metric K t T p x +
        (α * n / 2 - 1) * R t x +
        2 * (T - t) * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) -
        α * (T - t) * (R t x) ^ 2 +
        (α ^ 2 - α) * (T - t) * R t x * normGradSqFun (S.base.metric t) (f t) x) *
          Real.exp (α * f t x)
        ∂conjugateKernelMeasure S.base.metric K T p t) t := by
  let f := fun r => kernelPotential S.base.metric K r T p
  let w := fun r => perelmanDifferentialBracket (S.base.metric r) (T - r) (f r)
  let R := fun r => metricScalarAt (S.base.metric r)
  let ν := fun r => conjugateKernelMeasure S.base.metric K T p r
  have hf (r : ℝ) (hr : r ∈ Ioo a T) : ContMDiff I 𝓘(ℝ) ∞ (f r) :=
    kernelPotential_contMDiff hK hr.1.le hr.2 hTb p
  have hw (r : ℝ) (hr : r ∈ Ioo a T) : Continuous (w r) :=
    (perelmanDifferentialBracket_contMDiff (S.base.metric r) (T - r) (hf r hr)).continuous
  have hR (r : ℝ) : Continuous (R r) := (metricScalar_smooth (S.base.metric r)).continuous
  have he (r : ℝ) (hr : r ∈ Ioo a T) : Continuous (fun x => Real.exp (α * f r x)) :=
    Real.continuous_exp.comp (continuous_const.mul (hf r hr).continuous)
  have hi (r : ℝ) (hr : r ∈ Ioo a T) {χ : M → ℝ} (hc : Continuous χ) : Integrable χ (ν r) := by
    let : IsProbabilityMeasure (ν r) := hK.isProbabilityMeasure_conjugate hr.1.le hr.2.le hTb p
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum (r : ℝ) (hr : r ∈ Ioo a T) :
      (∫ x, (w r x + (T - r) * R r x) * Real.exp (α * f r x) ∂ν r) =
      (∫ x, Real.exp (α * f r x) * w r x ∂ν r) +
      ∫ x, ((T - r) * R r x) * Real.exp (α * f r x) ∂ν r := by
    erw [← integral_add (hi r hr ((he r hr).mul (hw r hr)))
      (hi r hr ((continuous_const.mul (hR r)).mul (he r hr)))]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.mul_apply]
    ring
  have hd := (integral_exp_kernelPotential_bracket_hasDerivAt
    S hS hflow hg hK ht hTb p α).add
      (integral_exp_kernelPotential_tau_scalar_hasDerivAt S hS hflow hg hK ht hTb p α)
  have hfc : Continuous (f t) := (hf t ht).continuous
  have hwc := hw t ht
  have hRc := hR t
  have hqc : Continuous (normGradSqFun (S.base.metric t) (f t)) :=
    (normGradSqFun_contMDiff (S.base.metric t) (hf t ht)).continuous
  have hAc : Continuous (fun x =>
      normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)) := by
    simpa only [metricRicci_apply] using
      (Tensor.RSTensor.normSq0S_smooth (S.base.metric t) (metricRicci (S.base.metric t))).continuous
  have hDc : Continuous (kernelSolitonDefectSq S.base.metric K t T p) :=
    (normSq_ricciHessian_shift_contMDiff (S.base.metric t) (hf t ht) (1 / (2 * (T - t)))).continuous
  have hiW : Integrable (fun x =>
      ((α * (-w t x / (T - t) + f t x / (T - t) -
        (Module.finrank ℝ E : ℝ) / (2 * (T - t))) -
        α ^ 2 * normGradSqFun (S.base.metric t) (f t) x) * w t x +
        2 * (T - t) * kernelSolitonDefectSq S.base.metric K t T p x) *
        Real.exp (α * f t x)) (ν t) := hi t ht (by fun_prop)
  have hiR : Integrable (fun x =>
      ((α * (Module.finrank ℝ E : ℝ) / 2 - 1) * R t x +
        2 * (T - t) * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) -
        α * (T - t) * (R t x) ^ 2 +
        (α ^ 2 - α) * (T - t) * R t x * normGradSqFun (S.base.metric t) (f t) x) *
        Real.exp (α * f t x)) (ν t) := hi t ht (by fun_prop)
  dsimp only
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · erw [← integral_add hiW hiR]
    apply integral_congr_ae
    filter_upwards with x
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact hsum r hr

variable [NeZero (Module.finrank ℝ E)]

/-- The actual weighted energy has a coercive negative derivative for small
exponent. Harnack's sign is derived; only a lower potential bound remains
as an independent geometric input. -/
theorem neg_deriv_integral_exp_kernelPotential_energy_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T α B : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / (2560 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hB : 0 ≤ B) (hflower : ∀ x, -B ≤ kernelPotential S.base.metric K t T p x) :
    let f := fun r => kernelPotential S.base.metric K r T p
    let w := fun r => perelmanDifferentialBracket (S.base.metric r) (T - r) (f r)
    let R := fun r => metricScalarAt (S.base.metric r)
    let n : ℝ := Module.finrank ℝ E;
    -deriv (fun r => ∫ x, (w r x + (T - r) * R r x) * Real.exp (α * f r x)
      ∂conjugateKernelMeasure S.base.metric K T p r) t ≤
      (((8 * B ^ 2 + 40 * n ^ 2) * α + 5 * n / 8) / (T - t)) *
        (∫ x, Real.exp (α * f t x) ∂conjugateKernelMeasure S.base.metric K T p t) -
      ((T - t) / 8) * ∫ x, Real.exp (α * f t x) *
        (normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x) +
          normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x))
        ∂conjugateKernelMeasure S.base.metric K T p t := by
  have hu : ContMDiff I 𝓘(ℝ) ∞ (fun x => K p T x t) :=
    (hK.smooth.contMDiff_spatial ht.1.le ht.2 hTb).comp (contMDiff_const.prodMk contMDiff_id)
  have hf := perelmanPotential_eq_kernelPotential hK ht.1.le ht.2 hTb p
  have hv (x : M) :=
    kernel_perelmanDifferentialBracket_nonpos S hS hflow hg hK ht.1.le ht.2 hTb p x
  have he := integral_density_exp_energy_source_le (S.base.metric t) (sub_pos.mpr ht.2)
    hu (hK.positive t T ht.1.le ht.2 hTb p) hα hB
    (fun x => by rw [hf]; exact hflower x) (fun x => by rw [hf]; exact hv x)
  dsimp only at he ⊢
  rw [hf] at he
  rw [(integral_exp_kernelPotential_energy_hasDerivAt S hS hflow hg hK ht hTb p α).deriv,
    ← integral_neg, conjugateKernelMeasure_of_lt S.base.metric K ht.2]
  simp_rw [integral_withDensity_eq_integral_toReal_smul
    hu.continuous.measurable.ennreal_ofReal (by simp)]
  simpa only [sliceVolume, ENNReal.toReal_ofReal (hK.positive t T ht.1.le ht.2 hTb p _).le,
    smul_eq_mul, kernelSolitonDefectSq, neg_mul, mul_neg, mul_assoc, mul_comm,
    mul_left_comm] using he

end RicciFlow.Bamler.Structure
