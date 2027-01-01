/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashCutoff
import RicciFlow.Analysis.Sobolev.CompactEnergy
import RicciFlow.Analysis.Entropy.WeightedContinuity

/-!
# Pointed Nash entropy tested against a locally Lipschitz square

The smooth square estimate extends to arbitrary signed chartwise locally
Lipschitz functions of positive square mass. One common-support smooth
approximation of the absolute value supplies all approximation and actual
gradient-energy convergence facts. Only an eventual tail has positive mass.
The original entropy reference, terminal metric and volume remain fixed.

This is the nonsmooth-cutoff step of Bamler I, arXiv:2008.07093v3, `Thm_NLC`.
No smoothness of intrinsic distance across its cut locus is assumed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Sobolev
open scoped Topology Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same kernel's original-reference Nash entropy tested against a
chartwise locally Lipschitz square. Signed functions and arbitrary zero sets
are allowed. All smooth approximations, integrability and energy limits are
produced from the actual terminal metric; positive mass is required only of
the original function. -/
theorem pointedNashEntropy_square_average_le_of_chart_locallyLipschitz
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t δ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hδ : 0 < δ) (ha : a ≤ t - δ) (htb : t ≤ b)
    {h : M → ℝ}
    (hh : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (h ∘ (extChartAt I α).symm))
    (hmass : 0 < ∫ x, h x ^ 2 ∂sliceVolume S.family.metric t) :
    let μ := sliceVolume S.family.metric t
    let m := ∫ x, h x ^ 2 ∂μ
    (2 / m) * (∫ x, pointedNashEntropy S.family.metric K (t - δ) t x * h x ^ 2 ∂μ) -
        (Module.finrank ℝ E : ℝ) * Real.log 2 ≤
      (4 * δ / m) * (∫ x, normGradSqFun (S.family.metric t) h x ∂μ) +
        (δ / m) * (∫ x, metricScalarAt (S.family.metric t) x * h x ^ 2 ∂μ) -
        (2 / m) * (∫ x, h x ^ 2 * Real.log (h x ^ 2) ∂μ) +
        2 * Real.log m -
        (Module.finrank ℝ E : ℝ) * Real.log (4 * Real.pi * δ) -
        3 * (Module.finrank ℝ E : ℝ) / 2 := by
  let g := S.family.metric t
  let μ := sliceVolume S.family.metric t
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hha (α : M) : LocallyLipschitzOn (extChartAt I α).target
      ((fun y => |h y|) ∘ (extChartAt I α).symm) :=
    RicciFlow.Analysis.Manifold.locallyLipschitzOn_abs (hh α)
  obtain ⟨L, hL, _, hhL, v, hv, hvl, hei, hel⟩ :=
    RicciFlow.Analysis.Manifold.exists_nonneg_smooth_compactSupport_uniform_gradient_approx
      g hha (HasCompactSupport.of_compactSpace _) (fun x => abs_nonneg (h x))
      isOpen_univ (subset_univ _)
  have hcont := continuous_of_chart_locallyLipschitz hha
  have hlimit (w : M → ℝ) (hw : Continuous w) (F : ℝ → ℝ)
      (hF : Continuous F) (hF0 : F 0 = 0) :=
    RicciFlow.Analysis.Entropy.integral_weight_mul_continuous_tendsto_of_uniform_compact_support
      (μ := μ) hL hw hF hF0 (fun j => (hv j).1.continuous) hcont
      (fun j => (hv j).2.1) hhL hvl
  have hlmass := (hlimit (fun _ => 1) continuous_const
    (fun z => z ^ 2) (continuous_id.pow 2) (by simp)).2.2
  simp only [one_mul, sq_abs] at hlmass
  have hlscalar := (hlimit (fun x => metricScalarAt g x) (metricScalar_smooth g).continuous
    (fun z => z ^ 2) (continuous_id.pow 2) (by simp)).2.2
  simp only [sq_abs] at hlscalar
  have hN : Continuous (pointedNashEntropy S.family.metric K (t - δ) t) :=
    (pointedNashEntropy_contMDiff hK ha (by linarith) htb).continuous
  have hlpointed := (hlimit (pointedNashEntropy S.family.metric K (t - δ) t) hN
    (fun z => z ^ 2) (continuous_id.pow 2) (by simp)).2.2
  simp only [sq_abs] at hlpointed
  have hlentropy := (hlimit (fun _ => 1) continuous_const
    (fun z => z ^ 2 * Real.log (z ^ 2))
    (Real.continuous_mul_log.comp (continuous_id.pow 2)) (by simp)).2.2
  simp only [one_mul, sq_abs] at hlentropy
  obtain ⟨_, _, hlenergy⟩ := integral_weighted_gradient_energy_tendsto_of_common_support
    g hL (w := fun _ => (1 : ℝ)) continuous_const
    (Eventually.of_forall fun _ => zero_le_one)
    (fun j => (hv j).1) (fun j => (hv j).2.1) hhL hei hel
  simp only [one_mul] at hlenergy
  have habs := integral_congr_ae (RicciFlow.Analysis.Manifold.ae_gradient_energy_abs_eq g hh)
  rw [habs] at hlenergy
  change Tendsto (fun j => ∫ x, normGradSqFun g (v j) x ∂μ) atTop
    (𝓝 (∫ x, normGradSqFun g h x ∂μ)) at hlenergy
  have hmne : (∫ x, h x ^ 2 ∂μ) ≠ 0 := hmass.ne'
  have hlleft := (((tendsto_const_nhds (x := (2 : ℝ))).div hlmass hmne).mul hlpointed).sub
    (tendsto_const_nhds (x := (Module.finrank ℝ E : ℝ) * Real.log 2))
  have hllog := ((Real.continuousAt_log hmne).tendsto.comp hlmass).const_mul (2 : ℝ)
  have hlright :=
    (((((((tendsto_const_nhds (x := 4 * δ)).div hlmass hmne).mul hlenergy).add
      (((tendsto_const_nhds (x := δ)).div hlmass hmne).mul hlscalar)).sub
      (((tendsto_const_nhds (x := (2 : ℝ))).div hlmass hmne).mul hlentropy)).add hllog).sub
      (tendsto_const_nhds (x := (Module.finrank ℝ E : ℝ) *
        Real.log (4 * Real.pi * δ)))).sub
      (tendsto_const_nhds (x := 3 * (Module.finrank ℝ E : ℝ) / 2))
  apply le_of_tendsto_of_tendsto hlleft hlright
  filter_upwards [hlmass.eventually (lt_mem_nhds hmass)] with j hj
  exact pointedNashEntropy_square_average_le S hS hK hg hflow hcarrier
    hδ ha htb (hv j).1 hj

end RicciFlow.Bamler.Entropy
