/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.WeightedSeparateSources
import RicciFlow.Bamler.Structure.WeightedPerelmanEvolution
import RicciFlow.Bamler.Structure.WeightedScalarEvolution
import RicciFlow.Bamler.Entropy.PointedHarnack

/-! # Separate differential bounds for the actual weighted kernel energies -/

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

/-- The actual weighted scalar expectation has a separate one-sided
differential bound. No entropy, connectedness or positive dimension is assumed. -/
theorem neg_deriv_integral_exp_kernelPotential_tau_scalar_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T α : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p : M) (hα : α ∈ Icc (0 : ℝ) (1 / 4)) :
    let f := fun r => kernelPotential S.base.metric K r T p
    let R := fun r => metricScalarAt (S.base.metric r)
    let n : ℝ := Module.finrank ℝ E;
    -deriv (fun r => ∫ x, ((T - r) * R r x) * Real.exp (α * f r x)
      ∂conjugateKernelMeasure S.base.metric K T p r) t ≤
      ((n / 2 + α * n ^ 2 / 8) / (T - t)) *
        (∫ x, Real.exp (α * f t x) ∂conjugateKernelMeasure S.base.metric K T p t) +
      (2 * (n + 4) * α * (T - t)) * (∫ x, Real.exp (α * f t x) *
        normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x)
        ∂conjugateKernelMeasure S.base.metric K T p t) +
      (2 * n * α * (T - t)) * ∫ x, Real.exp (α * f t x) *
        normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
        ∂conjugateKernelMeasure S.base.metric K T p t := by
  have hu : ContMDiff I 𝓘(ℝ) ∞ (fun x => K p T x t) :=
    (hK.smooth.contMDiff_spatial ht.1.le ht.2 hTb).comp (contMDiff_const.prodMk contMDiff_id)
  have hf := perelmanPotential_eq_kernelPotential hK ht.1.le ht.2 hTb p
  have he := integral_density_exp_scalar_source_le (S.base.metric t) (sub_pos.mpr ht.2)
    hu (hK.positive t T ht.1.le ht.2 hTb p) hα
  dsimp only at he ⊢
  rw [hf] at he
  rw [(integral_exp_kernelPotential_tau_scalar_hasDerivAt S hS hflow hg hK ht hTb p α).deriv,
    ← integral_neg, conjugateKernelMeasure_of_lt S.base.metric K ht.2]
  simp_rw [integral_withDensity_eq_integral_toReal_smul
    hu.continuous.measurable.ennreal_ofReal (by simp)]
  simpa only [sliceVolume, ENNReal.toReal_ofReal (hK.positive t T ht.1.le ht.2 hTb p _).le,
    smul_eq_mul, neg_mul, mul_neg, mul_assoc, mul_comm, mul_left_comm] using he

variable [NeZero (Module.finrank ℝ E)]

/-- The actual weighted bracket expectation has a separate differential
bound. Harnack's sign is produced by the same flow and kernel. -/
theorem neg_deriv_integral_exp_kernelPotential_bracket_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T α B : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p : M) (hα : α ∈ Icc (0 : ℝ) (1 / 4))
    (hB : 0 ≤ B) (hflower : ∀ x, -B ≤ kernelPotential S.base.metric K t T p x) :
    let f := fun r => kernelPotential S.base.metric K r T p
    let w := fun r => perelmanDifferentialBracket (S.base.metric r) (T - r) (f r)
    let n : ℝ := Module.finrank ℝ E;
    -deriv (fun r => ∫ x, Real.exp (α * f r x) * w r x
      ∂conjugateKernelMeasure S.base.metric K T p r) t ≤
      (α * (8 * B ^ 2 + 40 * n ^ 2) / (T - t)) *
        (∫ x, Real.exp (α * f t x) ∂conjugateKernelMeasure S.base.metric K T p t) +
      (320 * (n + 2) * α * (T - t)) * (∫ x, Real.exp (α * f t x) *
        normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x)
        ∂conjugateKernelMeasure S.base.metric K T p t) +
      (40 * n * α * (T - t)) * ∫ x, Real.exp (α * f t x) *
        normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
        ∂conjugateKernelMeasure S.base.metric K T p t := by
  have hu : ContMDiff I 𝓘(ℝ) ∞ (fun x => K p T x t) :=
    (hK.smooth.contMDiff_spatial ht.1.le ht.2 hTb).comp (contMDiff_const.prodMk contMDiff_id)
  have hf := perelmanPotential_eq_kernelPotential hK ht.1.le ht.2 hTb p
  have hv (x : M) :=
    kernel_perelmanDifferentialBracket_nonpos S hS hflow hg hK ht.1.le ht.2 hTb p x
  have he := integral_density_exp_bracket_source_le (S.base.metric t) (sub_pos.mpr ht.2)
    hu (hK.positive t T ht.1.le ht.2 hTb p) hα hB
    (fun x => by rw [hf]; exact hflower x) (fun x => by rw [hf]; exact hv x)
  dsimp only at he ⊢
  rw [hf] at he
  rw [(integral_exp_kernelPotential_bracket_hasDerivAt S hS hflow hg hK ht hTb p α).deriv,
    ← integral_neg, conjugateKernelMeasure_of_lt S.base.metric K ht.2]
  simp_rw [integral_withDensity_eq_integral_toReal_smul
    hu.continuous.measurable.ennreal_ofReal (by simp)]
  simpa only [sliceVolume, ENNReal.toReal_ofReal (hK.positive t T ht.1.le ht.2 hTb p _).le,
    smul_eq_mul, kernelSolitonDefectSq, neg_mul, mul_neg, mul_assoc, mul_comm,
    mul_left_comm] using he

end RicciFlow.Bamler.Structure
