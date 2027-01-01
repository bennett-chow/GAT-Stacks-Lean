/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAffineLaw
import OriginalSignedKernelSources

/-! # Smooth averages of the original chart observable -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- The original sampling law acts by translation and complex
dilation. The input need only be integrable on the chart ball.
All scales are nonzero with the sampled closed ball inside. -/
def nativeLawSmoothingContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (y : E) (s : ℝ) (f η : E → ℝ), Measurable f → IntegrableOn f (Metric.ball y s) ρ →
    ContDiff ℝ ∞ η → (∀ w, 0 ≤ η w) → (∀ w, 1 < ‖w‖ → η w = 0) →
    let π := ρ.withDensity (fun w => ENNReal.ofReal (η w))
    let U := {a : E × ℂ | a.2 ≠ 0 ∧ dist a.1 y + ‖a.2‖ < s}
    let G := fun (a : E × ℂ) (z : E) =>
      (‖a.2‖ ^ Module.finrank ℝ E)⁻¹ * η (a.2⁻¹ • (z - a.1))
    (∀ a ∈ U, Integrable (fun w => f (a.1 + a.2 • w)) π ∧
      (∫ w, f (a.1 + a.2 • w) ∂π) = ∫ z in Metric.ball y s, f z * G a z ∂ρ) ∧
    ContDiffOn ℝ ∞ (fun a : E × ℂ => ∫ w, f (a.1 + a.2 • w) ∂π) U

open Metric

/-- The support condition gives a literal zero off the chart
ball. Pull the integrable kernel back to the original law. -/
theorem native_law_smoothing : nativeLawSmoothingContract := by
  intro E _ _ _ _ _ ρ _ y s f η hf hi hη hn hs π U G
  obtain ⟨hg, hc⟩ := native_chart_kernel ρ y s f η hi hη
  have hu : U ⊆ {a : E × ℂ | a.2 ≠ 0} := fun _ h => h.1
  suffices h : ∀ a ∈ U, Integrable (fun w => f (a.1 + a.2 • w)) π ∧
      (∫ w, f (a.1 + a.2 • w) ∂π) = ∫ z in Metric.ball y s, f z * G a z ∂ρ from
    ⟨h, (hc.mono hu).congr (fun a ha => (h a ha).2)⟩
  intro a ha
  let A := fun w => a.1 + a.2 • w
  have hA : Measurable A := by unfold A; fun_prop
  have hD : π.map A = ρ.withDensity (fun z => ENNReal.ofReal (G a z)) :=
    native_affine_law ρ η a.1 a.2 hη.continuous.measurable ha.1
  have hG : Measurable (G a) := by
    unfold G
    exact measurable_const.mul (hη.continuous.measurable.comp (by fun_prop))
  have hp (z : E) : 0 ≤ G a z := mul_nonneg (by positivity) (hn _)
  have hzero (z : E) (hz : z ∉ Metric.ball y s) : f z * G a z = 0 := by
    have hh : 1 < ‖a.2⁻¹ • (z - a.1)‖ := by
      rw [norm_smul, norm_inv, lt_inv_mul_iff₀ (norm_pos_iff.mpr ha.1), mul_one,
        ← dist_eq_norm]
      rw [mem_ball, not_lt] at hz
      linarith only [dist_triangle z a.1 y, ha.2, hz]
    unfold G
    rw [hs _ hh, mul_zero, mul_zero]
  have hj : Integrable (fun z => f z * G a z) ρ :=
    (hg a ha.1).integrable_of_forall_notMem_eq_zero hzero
  have ht : ∀ᵐ z ∂ρ, ENNReal.ofReal (G a z) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun z => (ENNReal.ofReal (G a z)).toReal • f z) = fun z => f z * G a z := by
    funext z
    rw [ENNReal.toReal_ofReal (hp z), smul_eq_mul, mul_comm]
  constructor
  · apply (integrable_map_measure hf.aestronglyMeasurable hA.aemeasurable).mp
    rw [hD, integrable_withDensity_iff_integrable_smul₀' hG.ennreal_ofReal.aemeasurable ht, he]
    exact hj
  · rw [← integral_map hA.aemeasurable hf.aestronglyMeasurable, hD,
      integral_withDensity_eq_integral_toReal_smul hG.ennreal_ofReal ht, he,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_law_smoothing))

end DifferentialGeometry.PDE.RicciFlow
end
