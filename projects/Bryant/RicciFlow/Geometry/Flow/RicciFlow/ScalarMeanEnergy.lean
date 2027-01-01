/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ScalarExpectation
import RicciFlow.Geometry.Curvature.RicciHessianCoercivity

/-! # Scalar expectation bounded by later Ricci energy

Scalar expectation is nondecreasing in physical time. Integrating the intrinsic
trace/Young inequality on a later interval bounds its initial value by Ricci
energy. Reference: Chow--Lu--Ni, Hamilton's Ricci Flow, GSM77, chapter 2,
`RF scalar evolution`; no entropy or positive-dimension hypothesis is needed.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Later integrated Ricci energy controls the actual initial scalar expectation.
The earliest slab face, terminal Dirac slice and equal comparison times are
included. All spatial and temporal integrability is derived from the flow. -/
theorem mul_integral_conjugate_scalar_le_ricci_energy
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T κ : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d ≤ T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (hκ : 0 < κ) (p : M) :
    (d - s) * (∫ x, metricScalarAt (S.base.metric s) x
      ∂conjugateKernelMeasure S.base.metric K T p s) ≤
      κ / 2 * (∫ t in s..d, ∫ x,
        normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
          ∂conjugateKernelMeasure S.base.metric K T p t) +
        (d - s) * (Module.finrank ℝ E : ℝ) / (2 * κ) := by
  let F := fun t => ∫ x, metricScalarAt (S.base.metric t) x
    ∂conjugateKernelMeasure S.base.metric K T p t
  let G := fun t => ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
    ∂conjugateKernelMeasure S.base.metric K T p t
  have hi : IntervalIntegrable G volume s d :=
    (integral_conjugate_ricciSq_integrable_and_eq S hS hflow hg hK
      has hsd hdT hTb hcarrier p).1
  have hp (t : ℝ) (ht : t ∈ Icc s d) :
      F s ≤ κ / 2 * G t + (Module.finrank ℝ E : ℝ) / (2 * κ) := by
    let ν := conjugateKernelMeasure S.base.metric K T p t
    let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate
      (has.trans ht.1) (ht.2.trans hdT) hTb p
    have hR : Integrable (fun x => metricScalarAt (S.base.metric t) x) ν :=
      (metricScalar_smooth (S.base.metric t)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hG : Integrable (fun x =>
        normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)) ν := by
      have hc := (Tensor.RSTensor.normSq0S_smooth
        (S.base.metric t) (metricRicci (S.base.metric t))).continuous
      simpa only [metricRicci_apply] using
        hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hm := integral_mono hR
      ((hG.const_mul (κ / 2)).add (integrable_const ((Module.finrank ℝ E : ℝ) / (2 * κ))))
      (fun x => (le_abs_self _).trans (abs_scalar_le_scale_ricci_square (S.base.metric t) hκ x))
    simp only [Pi.add_apply] at hm
    rw [integral_add (hG.const_mul _) (integrable_const _), integral_const_mul,
      integral_const] at hm
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hm
    exact (integral_conjugate_scalar_mono S hS hflow hg hK has ht.1
      (ht.2.trans hdT) hTb ((Icc_subset_Icc le_rfl ht.2).trans hcarrier) p).trans hm
  have hh := intervalIntegral.integral_mono_on hsd
    (intervalIntegrable_const (c := F s))
    ((hi.const_mul (κ / 2)).add (intervalIntegrable_const
      (c := (Module.finrank ℝ E : ℝ) / (2 * κ)))) hp
  rw [intervalIntegral.integral_add (hi.const_mul _) (intervalIntegrable_const),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_const] at hh
  simpa only [smul_eq_mul, mul_div_assoc, F, G] using hh

end DifferentialGeometry.PDE.RicciFlow
