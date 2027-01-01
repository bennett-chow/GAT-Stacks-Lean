/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the scalar equation and its volume measures.
-/
import IntrinsicVolume
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Recover the pointwise scalar equation from a volume identity

On a proper time slice the two densities relative to a smooth reference
volume are continuous. Equality of measures gives equality almost everywhere,
and positivity of the reference volume on every nonempty open set removes
the exceptional set. No compactness of the regular locus is needed.
-/

noncomputable section

open Manifold ComplexManifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [FiniteDimensional ℂ F] [T2Space V] [SigmaCompactSpace V]

local notation "II" => 𝓘(ℝ, F)

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- The normalization n! times the Riemannian volume, corresponding
to the top power of the fundamental form for a Kähler metric. -/
def kahlerVolume (g : SmoothRiemannianMetric II V) : Measure V :=
  (riemannianVolumeMeasure (I := II) (M := V) g).withDensity
    (fun _ => ENNReal.ofReal ((Module.finrank ℂ F).factorial : ℝ))

/-- A continuous speed satisfying the Monge–Ampère measure identity is
the logarithmic speed for the same adapted ratio at every regular point. -/
theorem speed_of_measure (h g : SmoothRiemannianMetric II V) (R u : V → ℝ)
    (hR : Continuous R) (hp : ∀ v, 0 < R v) (hu : Continuous u)
    (he : kahlerVolume g = (adaptedVolume h R).withDensity
      (fun v => ENNReal.ofReal (Real.exp (u v / 2)))) :
    ∀ v, u v = 2 * Real.log (riemannianVolumeDensity h g v / R v) := by
  let μ := riemannianVolumeMeasure II V h
  let d := riemannianVolumeDensity h g
  let c : ℝ := (Module.finrank ℂ F).factorial
  let P := fun v => Real.exp (u v / 2)
  have : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite h
  have : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  have hc : 0 < c := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hd : Continuous d := (riemannianVolumeDensity_contMDiff h g).continuous
  have hP : Continuous P := Real.continuous_exp.comp (hu.div_const 2)
  have md : Measurable (fun v => ENNReal.ofReal (d v)) :=
    ENNReal.measurable_ofReal.comp hd.measurable
  have mc : Measurable (fun _ : V => ENNReal.ofReal c) := measurable_const
  have mR : Measurable (fun v => ENNReal.ofReal (c * R v)) :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul hR).measurable
  have mP : Measurable (fun v => ENNReal.ofReal (P v)) :=
    ENNReal.measurable_ofReal.comp hP.measurable
  unfold kahlerVolume adaptedVolume at he
  rw [riemannianVolumeMeasure_eq_withDensity h g, ← withDensity_mul μ md mc,
    ← withDensity_mul μ mR mP] at he
  have hae : d =ᵐ[μ] (fun v => R v * P v) := by
    have heq := (withDensity_eq_iff_of_sigmaFinite (μ := μ)
      (md.mul mc).aemeasurable (mR.mul mP).aemeasurable).mp he
    filter_upwards [heq] with v hv
    have hdv : 0 < d v := riemannianVolumeDensity_pos h g v
    have hPv : 0 < P v := Real.exp_pos _
    change ENNReal.ofReal (d v) * ENNReal.ofReal c =
      ENNReal.ofReal (c * R v) * ENNReal.ofReal (P v) at hv
    rw [← ENNReal.ofReal_mul hdv.le, ← ENNReal.ofReal_mul (mul_pos hc (hp v)).le] at hv
    have hreal := congrArg ENNReal.toReal hv
    rw [ENNReal.toReal_ofReal (mul_pos hdv hc).le,
      ENNReal.toReal_ofReal (mul_pos (mul_pos hc (hp v)) hPv).le, mul_comm (d v) c,
      mul_assoc] at hreal
    exact mul_left_cancel₀ hc.ne' hreal
  intro v
  have hv : riemannianVolumeDensity h g v = R v * Real.exp (u v / 2) :=
    congrFun (Measure.eq_of_ae_eq hae hd (hR.mul hP)) v
  rw [hv, mul_div_cancel_left₀ _ (hp v).ne', Real.log_exp]
  ring

end MMPCheck

end
