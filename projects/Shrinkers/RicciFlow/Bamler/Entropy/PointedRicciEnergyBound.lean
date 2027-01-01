/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedEnergyBounds
import RicciFlow.Geometry.Flow.RicciFlow.ScalarExpectation

/-! # Uniform actual Ricci energy from the sharp pointed energy bound -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar mean is at most the sharp pointed Perelman energy bound.
No entropy anchor, selfsimilarity or connectedness assumption is needed. -/
theorem integral_conjugate_scalar_le_dim_div_backward_time
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b) (hn : 0 < Module.finrank ℝ E) (p : M) :
    (∫ x, metricScalarAt (S.base.metric s) x
      ∂conjugateKernelMeasure S.base.metric K T p s) ≤
        (Module.finrank ℝ E : ℝ) / (2 * (T - s)) := by
  let ν := conjugateKernelMeasure S.base.metric K T p s
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hsT.le hTb p
  have hf := kernelPotential_contMDiff hK has hsT hTb p
  have hRc := (metricScalar_smooth (S.base.metric s)).continuous
  have hqc := (normGradSqFun_contMDiff (S.base.metric s) hf).continuous
  have hRi : Integrable (fun x => metricScalarAt (S.base.metric s) x) ν :=
    hRc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEi : Integrable (fun x =>
      normGradSqFun (S.base.metric s) (kernelPotential S.base.metric K s T p) x +
        metricScalarAt (S.base.metric s) x) ν :=
    (hqc.add hRc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm := integral_mono hRi hEi (fun x =>
    le_add_of_nonneg_left (metric_inner_self_nonneg (S.base.metric s) x
      (gradientFun (S.base.metric s) (kernelPotential S.base.metric K s T p) x)))
  have he := pointedPerelmanEnergy_le S hS hK hg hTb hflow hcarrier
    ⟨sub_pos.mpr hsT, sub_le_sub_left has T⟩ hn p
  simp only [sub_sub_cancel, SolutionOn.family_metric] at he
  rw [densityPerelmanEnergy_eq_kernelPotential_energy hK has hsT hTb] at he
  exact hm.trans he

/-- The initial scalar lower bound and sharp terminal scalar mean give a
uniform Ricci-energy budget. The actual scalar-expectation evolution also
supplies time integrability, including a singleton interval. -/
theorem conjugate_ricci_energy_integrable_and_le_of_initial_scalar_lower
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s d T Rmin : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hn : 0 < Module.finrank ℝ E) (p : M)
    (hR : ∀ x, Rmin ≤ metricScalarAt (S.base.metric s) x) :
    let F := fun t => ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤
      ((Module.finrank ℝ E : ℝ) / (2 * (T - d)) - Rmin) / 2 := by
  dsimp only
  have he := integral_conjugate_ricciSq_integrable_and_eq S hS hflow hg hK has hsd
    hdT.le hTb (fun t ht => hcarrier ⟨has.trans ht.1, ht.2.trans hdT.le⟩) p
  have hu := integral_conjugate_scalar_le_dim_div_backward_time S hS hK hg hflow hcarrier
    (has.trans hsd) hdT hTb hn p
  have hl : Rmin ≤ ∫ x, metricScalarAt (S.base.metric s) x
      ∂conjugateKernelMeasure S.base.metric K T p s := by
    let := hK.isProbabilityMeasure_conjugate has (hsd.trans_lt hdT).le hTb p
    have hi : Integrable (fun x => metricScalarAt (S.base.metric s) x)
        (conjugateKernelMeasure S.base.metric K T p s) :=
      (metricScalar_smooth (S.base.metric s)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hh := integral_mono (integrable_const Rmin) hi hR
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using hh
  exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mp he.1,
    by linarith only [he.2, hu, hl]⟩

end RicciFlow.Bamler.Entropy
