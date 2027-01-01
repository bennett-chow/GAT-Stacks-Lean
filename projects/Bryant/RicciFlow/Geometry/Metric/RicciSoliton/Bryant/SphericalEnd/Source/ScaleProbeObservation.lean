/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Continuous real observations of two independent kernel samples

A bounded function of the distance between independent heat samples is
intrinsic to the measured slice. Varying the physical time and distance
scale simultaneously is continuous in a stationary presentation, even
when no uniform moment or compact support is available.
-/
open MeasureTheory Set
open scoped Topology BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Expectation of a bounded continuous function of the rescaled distance
between two independent points distributed according to the slice measure. -/
def pairDistanceProbe (φ : ℝ →ᵇ ℝ) (c : ℝ) (μ : ProbabilityMeasure X) : ℝ :=
  ∫ p : X × X, φ (c * dist p.1 p.2) ∂(μ.prod μ)

theorem abs_pairDistanceProbe_le (φ : ℝ →ᵇ ℝ) (c : ℝ) (μ : ProbabilityMeasure X) :
    |pairDistanceProbe φ c μ| ≤ ‖φ‖ := by
  apply abs_integral_le_integral_abs.trans
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (integrable_const _) (ae_of_all _ fun _ => φ.norm_coe_le_norm _)).trans_eq (by simp)

variable [BorelSpace X] [SecondCountableTopology X]

/-- Weak convergence of the sampling law and ordinary convergence of the
length multiplier jointly imply convergence of the distance observation. -/
theorem continuous_pairDistanceProbe (φ : ℝ →ᵇ ℝ) :
    Continuous fun p : ℝ × ProbabilityMeasure X => pairDistanceProbe φ p.1 p.2 := by
  let H : ℝ × (X × X) →ᵇ ℝ := φ.compContinuous
    ⟨fun z => z.1 * dist z.2.1 z.2.2,
      continuous_fst.mul (continuous_snd.fst.dist continuous_snd.snd)⟩
  have hd : Continuous (fun p : ℝ × ProbabilityMeasure X => diracProba p.1) :=
    continuous_diracProba.comp continuous_fst
  have hp : Continuous (fun p : ℝ × ProbabilityMeasure X => p.2.prod p.2) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_snd.prodMk continuous_snd)
  have h := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction H).comp
    (ProbabilityMeasure.continuous_prod.comp (hd.prodMk hp))
  convert h using 1
  ext p
  change _ = ∫ z, H z ∂(Measure.dirac p.1).prod (p.2.prod p.2)
  have hm : Measurable (Prod.mk p.1 : X × X → ℝ × (X × X)) := by fun_prop
  rw [Measure.dirac_prod, integral_map hm.aemeasurable
    H.continuous.aestronglyMeasurable]
  rfl

/-- A fixed negative-time slab can be averaged continuously in a scale
parameter if its distance multiplier and slice laws vary continuously.
The functions are given on the whole real time line; clipping time to any
closed slab supplies this extension without assuming endpoint limits. -/
theorem continuous_slab_pairDistanceProbe {S : Type*} [TopologicalSpace S]
    (φ : ℝ →ᵇ ℝ) (c : S × ℝ → ℝ) (μ : S × ℝ → ProbabilityMeasure X)
    (hc : Continuous c) (hμ : Continuous μ) (a b : ℝ) :
    Continuous fun s => ∫ t in a..b, pairDistanceProbe φ (c (s,t)) (μ (s,t)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s t => pairDistanceProbe φ (c (s,t)) (μ (s,t)))
    ((continuous_pairDistanceProbe φ).comp (hc.prodMk hμ)) a b

end
end BryantBlueprint.SphericalEnd
