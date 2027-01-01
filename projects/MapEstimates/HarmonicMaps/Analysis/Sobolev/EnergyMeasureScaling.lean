/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyMeasure
import HarmonicMaps.MeasureTheory.Affine

/-!
# Exact scaling of finite energy measures

The actual weak-derivative chain rule and Haar Jacobian give the measure scaling
law for positive affine blow-ups, without stationarity or smoothness assumptions.
-/
open MeasureTheory Set Filter
open scoped NNReal BoundedContinuousFunction Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Pushing the energy measure of `x ↦ u(b+r•x)` back to the original domain
multiplies the original measure by the exact factor `r^(2-d)`. -/
theorem map_weakEnergyMeasure_compAddSmul
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (b : E) {r : ℝ} (hr : 0 < r) :
    (weakEnergyMeasure (fun j => (hu j).compAddSmul b hr.ne')).map (fun x => b + r • x) =
      (r ^ (2 - (d : ℝ))).toNNReal • weakEnergyMeasure hu := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro φ
  let e : E ≃ᵐ E :=
    (MeasurableEquiv.smul₀ r hr.ne').trans (MeasurableEquiv.addLeft b)
  rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_smul,
    integral_smul_nnreal_measure, integral_weakEnergyMeasure]
  change (∫ x, φ x ∂(weakEnergyMeasure (fun j => (hu j).compAddSmul b hr.ne') :
    Measure E).map e) = _
  rw [integral_map_equiv e, integral_weakEnergyMeasure]
  change (∫ x in (fun y => b + r • y) ⁻¹' Ω,
    weakEnergyDensity (fun j => (hu j).compAddSmul b hr.ne') x * φ (b + r • x)) = _
  simp_rw [weakEnergyDensity_compAddSmul, mul_assoc]
  rw [integral_const_mul,
    integral_comp_add_smul volume (fun z => weakEnergyDensity hu z * φ z) b hr.ne' Ω,
    finrank_euclideanSpace_fin, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (Real.rpow_nonneg hr.le _)]
  rw [abs_of_pos (inv_pos.mpr (pow_pos hr d)),
    Real.rpow_sub hr, Real.rpow_two, Real.rpow_natCast]
  ring

/-- The energy measure of an affine blow-up is the rescaled push-forward by the
inverse affine map. This identity retains the full measure, not just its mass. -/
theorem weakEnergyMeasure_compAddSmul
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (b : E) {r : ℝ} (hr : 0 < r) :
    weakEnergyMeasure (fun j => (hu j).compAddSmul b hr.ne') =
      (r ^ (2 - (d : ℝ))).toNNReal •
        (weakEnergyMeasure hu).map (fun y => r⁻¹ • (y - b)) := by
  apply FiniteMeasure.toMeasure_injective
  have hh := congrArg
    (fun ν : FiniteMeasure E => (ν : Measure E).map (fun y => r⁻¹ • (y - b)))
    (map_weakEnergyMeasure_compAddSmul hu b hr)
  simp only [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_smul] at hh ⊢
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hh
  have he : (fun y : E => r⁻¹ • (y - b)) ∘ (fun x => b + r • x) = id := by
    funext x
    simp only [Function.comp_def, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne',
      one_smul, id_eq]
  rw [he, Measure.map_id, Measure.map_smul (hf := by fun_prop)] at hh
  exact hh

/-- A fixed affine blow-up preserves weak convergence with the exact measure scaling. -/
theorem tendsto_weakEnergyMeasure_compAddSmul
    {ι : Type*} {l : Filter ι}
    {us : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    {μ : FiniteMeasure E} (hμ : Tendsto (fun i => weakEnergyMeasure (hus i)) l (𝓝 μ))
    (b : E) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => weakEnergyMeasure (fun j => (hus i j).compAddSmul b hr.ne')) l
      (𝓝 ((r ^ (2 - (d : ℝ))).toNNReal • μ.map (fun y => r⁻¹ • (y - b)))) := by
  have hh := (FiniteMeasure.continuous_map
    (show Continuous (fun y : E => r⁻¹ • (y - b)) by fun_prop)).tendsto μ |>.comp hμ
  simpa only [weakEnergyMeasure_compAddSmul _ _ hr, Function.comp_def] using!
    hh.const_smul (r ^ (2 - (d : ℝ))).toNNReal
end DeGiorgi
