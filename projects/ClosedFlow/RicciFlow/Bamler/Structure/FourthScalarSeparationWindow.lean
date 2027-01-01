/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedFourthScalarSubband
import RicciFlow.Bamler.Entropy.PointedFourthScalarIntegral

/-! # Actual fourth scalar errors on the separation window

The shortened window in `Cl_nabzizj_geq_la2` keeps all backward pole gaps
between rho and twice rho while preserving a time interval of length rho/2.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Original selfsimilarity and the original Nash anchor give a continuous
fourth scalar-error integral with arbitrarily small time integral on the
common separation window. Its pole may be later than the base time. -/
theorem IsAlmostSelfsimilar.fourth_scalar_error_on_separation_window
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ ε ρ Y : ℝ} {q : M}
    (hU : IsAlmostSelfsimilar S K U δ 1 q) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hUb : U ≤ b)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioo (0 : ℝ) 1) (hερ : ε ≤ ρ / 2)
    (hTU : T ≤ U) (hUT : U - T ≤ ρ / 10)
    (hsmall : δ ≤ weightedScalarTraceSolitonThreshold (Module.finrank ℝ E) Y ε)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (U - 1) U q) :
    let F := fun t => ∫ x,
      |-(U - t) * (normGradSqFun (S.base.metric t)
        (kernelPotential S.base.metric K t U q) x + metricScalarAt (S.base.metric t) x) +
        kernelPotential S.base.metric K t U q x -
          pointedNashEntropy S.base.metric K (U - 1) U q|
            ∂conjugateKernelMeasure S.base.metric K U q t
    ContinuousOn F (Icc (T - 3 * ρ / 2) (T - ρ)) ∧
      (∫ t in (T - 3 * ρ / 2)..(T - ρ), F t) ≤ ε := by
  have hδ : δ ≤ ε / 2 := hsmall.trans (min_le_left _ _)
  have hδquarter : δ ≤ 1 / 4 := by linarith only [hδ, hερ, hρ.2]
  have hδinv := inv_anti₀ hU.epsilon_pos hδquarter
  norm_num at hδinv
  have ha' : a ≤ T - δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one] using ha
  have hεhalf : ε ≤ 1 / 2 := by linarith only [hερ, hρ.2]
  have hεinv := inv_anti₀ hε.1 hεhalf
  norm_num at hεinv
  have hsd : T - 3 * ρ / 2 ≤ T - ρ := by linarith only [hρ.1]
  have htime : Icc (T - 3 * ρ / 2) (T - ρ) ⊆ Ioo a U := by
    intro t ht
    constructor <;> linarith only [ht.1, ht.2, ha', hδinv, hρ.1, hρ.2, hTU]
  have hband : Icc (T - 3 * ρ / 2) (T - ρ) ⊆
      Icc (splittingStart U ε 1) (splittingEnd U ε 1) := by
    intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Icc]
    constructor <;> linarith only [ht.1, ht.2, hUT, hTU, hρ.2, hερ, hεinv]
  have haU : a ≤ splittingStart U δ 1 := by
    simp only [splittingStart, one_pow, mul_one]
    linarith only [ha', hTU]
  have hc := integral_exp_kernelPotential_fourth_scalar_error_continuousOn S hS hK hg hUb
    (fun t ht => hcarrier ⟨ht.1.le, ht.2.le.trans hUb⟩) q
    (pointedNashEntropy S.base.metric K (U - 1) U q) 0
  have hi := hU.weighted_fourth_scalar_error_on_subband hS hK hg haU hUb
    (fun t ht => hflow ⟨ht.1, ht.2.trans_le hUb⟩)
    (fun t ht => hcarrier ⟨ht.1, ht.2.trans hUb⟩) hε hδ
    (show (0 : ℝ) ∈ Icc 0 (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))) from
      ⟨le_rfl, by positivity⟩)
    (by simpa only [one_pow, SolutionOn.family_metric] using hanchor) hsd hband
  have hb := hi.2.trans
    (weightedScalarTraceSolitonError_le_of_le_threshold (Module.finrank ℝ E) Y hε.1 hsmall)
  refine ⟨?_, ?_⟩
  · simpa only [zero_mul, Real.exp_zero, mul_one] using hc.mono htime
  · simpa only [one_pow, inv_one, one_mul, zero_mul, Real.exp_zero, mul_one,
      SolutionOn.family_metric] using hb

end RicciFlow.Bamler.Structure
