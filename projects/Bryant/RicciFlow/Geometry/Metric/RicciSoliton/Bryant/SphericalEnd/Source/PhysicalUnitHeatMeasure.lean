/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartNashThreshold
import RicciFlow.Bamler.Entropy.KernelPotentialComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-! # The physical row written against volume in units of its own heat lag -/
noncomputable section
open Set MeasureTheory Real Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

/-- Expressing the original compact conjugate law in its own parabolic units removes
the time factor from its exponential density without modifying its potential. -/
theorem physical_heat_measure_unit_volume (j : ℕ) (s t : physicalWindow j) (hst : s < t)
    (p : S.Space) :
    let g := (B.originalSolution j).base.metric
    let K := B.normalizedKernel j
    let F := kernelPotential g K s t p
    let g' := scaleMetric ((t : ℝ) - s)⁻¹ (inv_pos.mpr (sub_pos.mpr hst)) (g s)
    conjugateKernelMeasure g K t p s = (riemannianVolumeMeasure (𝓡 4) S.Space g').withDensity
      (fun x => ENNReal.ofReal (((4 * π)⁻¹ * exp (-F x / 2)) ^ 2)) := by
  intro g K F g'
  let τ := (t : ℝ)-s
  have hτ : 0 < τ := sub_pos.mpr hst
  have hc : 0 < 4*π := by positivity
  have hn : Module.finrank ℝ (Euc 4) = 4 := finrank_euclideanSpace_fin
  have hK : IsEvolvingHeatKernel g s t K := B.rescaled j s t hst (ordConnected_Ioc.out s.2 t.2)
  have he (x : S.Space) : ((4*π)⁻¹ * exp (-F x / 2))^2 = τ^2 * K p t x s := by
    have hp := kernelPotential_eq_normalized_log hK le_rfl hst le_rfl hτ p x
    change F x = -log (τ ^ ((Module.finrank ℝ (Euc 4) : ℝ)/2) * K p t x s) -
      (Module.finrank ℝ (Euc 4) : ℝ)/2 * log (4*π*(τ/τ)) at hp
    norm_num [hn,hτ.ne'] at hp
    have hp' : exp (-F x) = (τ^2 * K p t x s) * (4*π)^2 := by
      have h' : -F x = log (τ^2 * K p t x s) + log ((4*π)^2) := by
        rw [log_pow]; norm_num only [Nat.cast_ofNat, Real.rpow_two] at hp ⊢; linarith
      rw [h',exp_add,exp_log (mul_pos (sq_pos_of_pos hτ) (hK.positive s t le_rfl hst le_rfl p x)),
        exp_log (sq_pos_of_pos hc)]
    rw [mul_pow,sq (exp _),← exp_add,show -F x / 2 + -F x / 2 = -F x by ring,hp']
    field_simp
  have hpow : ENNReal.ofReal (sqrt τ⁻¹) ^ 4 = ENNReal.ofReal (τ⁻¹ ^ 2) := by
    rw [← ENNReal.ofReal_pow (sqrt_nonneg _)]
    congr 1
    rw [show (4:ℕ)=2*2 by decide, pow_mul, Real.sq_sqrt (inv_nonneg.mpr hτ.le)]
  rw [conjugateKernelMeasure_of_lt g K hst, volume_scaleMetric,hn,hpow,withDensity_smul_measure]
  have hmeas : Measurable (fun x : S.Space => ENNReal.ofReal (((4*π)⁻¹ * exp (-F x/2))^2)) := by
    have hf : Continuous F := (kernelPotential_contMDiff hK le_rfl hst le_rfl p).continuous
    fun_prop
  rw [← withDensity_smul _ hmeas]
  apply withDensity_congr_ae
  filter_upwards with x
  rw [Pi.smul_apply,smul_eq_mul,he,← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp

end BryantBlueprint.PhysicalSourceSlabs
