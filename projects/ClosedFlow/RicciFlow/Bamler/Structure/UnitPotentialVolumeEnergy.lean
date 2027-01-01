/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.UnitFiberPotentialEnergy

/-! # Ordinary-volume potential energy for the actual four-dimensional kernel

The original normalization gives `exp(-f) = (4πτ)² K` in dimension four.
The identity below retains the supplied kernel and ordinary Riemannian volume;
there is no probability-normalized volume or hidden covering factor.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩
private local instance (X : ClosedUnitRicciSource.{u} E) (s : ℝ) :
    IsFiniteMeasure (sliceVolume X.data.S.base.metric s) :=
  DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (X.data.S.base.metric s)

/-- The exact ordinary-volume/probability conversion for the SAME original
kernel potential, at any strict earlier time. The scalar weight is arbitrary. -/
theorem ClosedUnitRicciSource.integral_potential_weight_eq_conjugate
    (hdim : Module.finrank ℝ E = 4) (X : ClosedUnitRicciSource.{u} E)
    {s : ℝ} (has : X.kernelStart ≤ s) (hst : s < X.time) (w : X.data.M → ℝ) :
    (∫ x, w x * Real.exp (-kernelPotential X.data.S.base.metric X.kernel s X.time
      X.data.basepoint x) ∂sliceVolume X.data.S.base.metric s) =
      (4 * Real.pi * (X.time - s)) ^ 2 *
        ∫ x, w x ∂conjugateKernelMeasure
          X.data.S.base.metric X.kernel X.time X.data.basepoint s := by
  have hτ : 0 < X.time - s := sub_pos.mpr hst
  have hD : 0 < 4 * Real.pi * (X.time - s) := by positivity
  have hpotential (x : X.data.M) :
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel s X.time X.data.basepoint x) =
        (4 * Real.pi * (X.time - s)) ^ 2 * X.kernel X.data.basepoint X.time x s := by
    have hlog : -kernelPotential X.data.S.base.metric X.kernel s X.time X.data.basepoint x =
        (2 : ℕ) * Real.log (4 * Real.pi * (X.time - s)) +
          Real.log (X.kernel X.data.basepoint X.time x s) := by
      simp only [kernelPotential, hdim, Nat.cast_ofNat]
      ring
    rw [hlog, Real.exp_add, Real.exp_nat_mul, Real.exp_log hD,
      Real.exp_log (X.isKernel.positive s X.time has hst le_rfl X.data.basepoint x)]
  have hk : Continuous (fun x => X.kernel X.data.basepoint X.time x s) :=
    (X.isKernel.smooth.contMDiff_spatial has hst le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hrow : (∫ x, w x ∂conjugateKernelMeasure
      X.data.S.base.metric X.kernel X.time X.data.basepoint s) =
      ∫ x, X.kernel X.data.basepoint X.time x s * w x ∂sliceVolume X.data.S.base.metric s := by
    rw [conjugateKernelMeasure_of_lt _ _ hst,
      integral_withDensity_eq_integral_toReal_smul hk.measurable.ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_ofReal (X.isKernel.positive s X.time has hst le_rfl
      X.data.basepoint _).le, smul_eq_mul]
  rw [hrow, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [hpotential]
  ring

/-- On the slicing band, the actual ordinary-volume fourth-gradient energy
is bounded by `(4π)²` times the original tau-fourth conjugate moment. -/
theorem ClosedUnitRicciSource.potential_gradient_volume_energy_le_conjugate_moment
    (hdim : Module.finrank ℝ E = 4) (X : ClosedUnitRicciSource.{u} E)
    {s : ℝ} (has : X.kernelStart ≤ s) (hs : s ∈ Icc (X.time - 2) (X.time - 1)) :
    (∫ x, normGradSqFun (X.data.S.base.metric s)
      (kernelPotential X.data.S.base.metric X.kernel s X.time X.data.basepoint) x ^ 2 *
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel s X.time X.data.basepoint x)
        ∂sliceVolume X.data.S.base.metric s) ≤
      (4 * Real.pi) ^ 2 *
        ∫ x, (X.time - s) ^ 4 * normGradSqFun (X.data.S.base.metric s)
          (kernelPotential X.data.S.base.metric X.kernel s X.time X.data.basepoint) x ^ 2
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s := by
  have hst : s < X.time := by linarith only [hs.2]
  let w : X.data.M → ℝ := fun x => normGradSqFun (X.data.S.base.metric s)
    (kernelPotential X.data.S.base.metric X.kernel s X.time X.data.basepoint) x ^ 2
  let A := ∫ x, w x ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hτ : 1 ≤ X.time - s := by linarith only [hs.2]
  have hτsq : 1 ≤ (X.time - s) ^ 2 := by nlinarith only [hτ]
  have hpow : (X.time - s) ^ 2 ≤ (X.time - s) ^ 4 := by
    nlinarith only [mul_nonneg (sq_nonneg (X.time - s)) (sub_nonneg.mpr hτsq)]
  rw [X.integral_potential_weight_eq_conjugate hdim has hst w, integral_const_mul]
  change (4 * Real.pi * (X.time - s)) ^ 2 * A ≤ (4 * Real.pi) ^ 2 * ((X.time - s) ^ 4 * A)
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hA)
    (sq_nonneg (4 * Real.pi))
  nlinarith only [hm]

end RicciFlow.Bamler.Structure
