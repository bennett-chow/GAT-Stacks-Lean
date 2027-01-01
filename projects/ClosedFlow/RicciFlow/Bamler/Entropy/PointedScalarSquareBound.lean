/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedRicciEnergyBound
import RicciFlow.Geometry.Curvature.RicciHessianCoercivity

/-! # Actual scalar-square budget from a single scalar lower bound

The sharp pointed Ricci energy and scalar trace inequality need no entropy.
Chow--Lu--Ni, Hamilton's Ricci Flow, GSM77, tex/chapters/chapter2.tex,
equation RF scalar evolution, fixes the physical-time convention.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Matrix ENNReal
namespace RicciFlow.Bamler.Entropy
section ScalarSource
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The ACTUAL scalar-square budget on the stopping interval follows from
one initial scalar lower bound, sharp pointed energy and scalar evolution.
Neither an entropy anchor nor a Ricci/scalar energy bound is an input. -/
theorem scalar_sq_integrable_and_le_on_short_unit_band
    (hdim : Module.finrank ℝ E = 4)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b ε : ℝ} {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a 0 ⊆ J.regular) (hcarrier : Icc a 0 ⊆ J.carrier)
    (hε : 0 < ε) (ha : a ≤ -ε) (hb : 0 ≤ b) (p : M)
    (hR : ∀ x, -ε ≤ metricScalarAt (S.base.metric (-ε)) x) :
    IntegrableOn (fun t => ∫ x, metricScalarAt (S.base.metric t) x ^ 2
      ∂conjugateKernelMeasure S.base.metric K 0 p t) (Icc (-ε) (-ε / 2)) ∧
    (∫ t in (-ε)..(-ε / 2), ∫ x, metricScalarAt (S.base.metric t) x ^ 2
      ∂conjugateKernelMeasure S.base.metric K 0 p t) ≤ 8 / ε + 2 * ε := by
  let ν := fun t => conjugateKernelMeasure S.base.metric K 0 p t
  let G := fun t => ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) ∂ν t
  let F := fun t => ∫ x, metricScalarAt (S.base.metric t) x ^ 2 ∂ν t
  have huv : -ε < -ε / 2 := by linarith only [hε]
  have hv0 : -ε / 2 < 0 := by linarith only [hε]
  have ha0 : a < 0 := by linarith only [ha, hε]
  have htime (t : ℝ) (ht : t ∈ Icc (-ε) (-ε / 2)) : t ∈ Icc a 0 :=
    ⟨ha.trans ht.1, ht.2.trans hv0.le⟩
  have hscalar : ContinuousOn (fun q : ℝ × M => metricScalarAt (S.base.metric q.1) q.2)
      (Icc (-ε) (-ε / 2) ×ˢ univ) := by
    simpa only [SolutionOn.scalar, SolutionFamily.scalar, SolutionOn.family] using
      hS.scalarCont.mono (prod_mono (fun t ht => hcarrier (htime t ht)) Subset.rfl)
  have hFc : ContinuousOn F (Icc (-ε) (-ε / 2)) :=
    hK.continuousOn_conjugate_moving_integral hg ha0 hb p htime
      (fun t x => metricScalarAt (S.base.metric t) x ^ 2) (hscalar.pow 2)
  have hFi : IntervalIntegrable F volume (-ε) (-ε / 2) :=
    hFc.intervalIntegrable_of_Icc huv.le
  have henergy := conjugate_ricci_energy_integrable_and_le_of_initial_scalar_lower
    S hS hK hg hflow hcarrier ha huv.le hv0 hb (by omega : 0 < Module.finrank ℝ E) p hR
  have hGi : IntervalIntegrable G volume (-ε) (-ε / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv.le).mpr henergy.1
  have hformula : ((Module.finrank ℝ E : ℝ) / (2 * (0 - (-ε / 2))) - -ε) / 2 =
      (4 / ε + ε) / 2 := by
    rw [hdim]
    norm_num only [Nat.cast_ofNat]
    ring
  have hGb : (∫ t in (-ε)..(-ε / 2), G t) ≤ (4 / ε + ε) / 2 := by
    simpa only [hformula] using henergy.2
  have hpoint (t : ℝ) (ht : t ∈ Icc (-ε) (-ε / 2)) : F t ≤ 4 * G t := by
    let _ : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (htime t ht).1 (htime t ht).2 hb p
    have hRc := (metricScalar_smooth (S.base.metric t)).continuous
    have hAc : Continuous
        (fun x => normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)) := by
      simpa only [metricRicci_apply] using
        (Tensor.RSTensor.normSq0S_smooth (S.base.metric t)
          (metricRicci (S.base.metric t))).continuous
    have hiR := (hRc.pow 2).integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    have hiA := hAc.integrable_of_hasCompactSupport (μ := ν t) (HasCompactSupport.of_compactSpace _)
    change (∫ x, metricScalarAt (S.base.metric t) x ^ 2 ∂ν t) ≤ 4 *
      ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) ∂ν t
    rw [← integral_const_mul]
    apply integral_mono hiR (hiA.const_mul 4)
    intro x
    simpa only [Pi.pow_apply, hdim, Nat.cast_ofNat] using
      scalar_sq_le_dim_mul_normSq_ricci (S.base.metric t) x
  have hh := intervalIntegral.integral_mono_on huv.le hFi (hGi.const_mul 4) hpoint
  rw [intervalIntegral.integral_const_mul] at hh
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le huv.le).mp hFi, ?_⟩
  calc
    _ ≤ 4 * ∫ t in (-ε)..(-ε / 2), G t := hh
    _ ≤ 4 * ((4 / ε + ε) / 2) := mul_le_mul_of_nonneg_left hGb (by norm_num)
    _ = _ := by ring
end ScalarSource
end RicciFlow.Bamler.Entropy
