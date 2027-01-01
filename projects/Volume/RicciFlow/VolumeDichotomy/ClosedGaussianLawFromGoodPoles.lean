/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineFourierIdentification
import RicciFlow.VolumeDichotomy.ClosedLineHeatModes

/-! # Identifying the Gaussian height distribution from converging geometric poles -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BoundedContinuousFunction
namespace RicciFlow.VolumeDichotomy

/-- If a moving geometric pole has vanishing unit-gradient Fourier errors and
its height converges, the physical limiting transition measure has precisely
the line heat law at that height. All phases and frequencies use the same poles. -/
theorem closedLine_height_law_of_good_poles {X Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Z] (μ : Measure X) [IsFiniteMeasure μ]
    (ν : ℕ → Measure Z) (F : X → ℝ) (f : ℕ → Z → ℝ) (hF : AEMeasurable F μ)
    (tests : ∀ ψ : ℝ →ᵇ ℝ, Tendsto (fun i => ∫ z, ψ (f i z) ∂ν i) atTop (𝓝 (∫ x, ψ (F x) ∂μ)))
    {s t : ℝ} (hst : s ≤ t) (a : ℕ → ℝ) {b : ℝ} (ha : Tendsto a atTop (𝓝 b))
    (good : ∀ k θ : ℝ, Tendsto (fun i => ENNReal.ofReal
        |(∫ z, Real.cos (k*z-θ) ∂gaussianReal (a i) (2 * Real.toNNReal (t-s))) -
          ∫ z, Real.cos (k*f i z-θ) ∂ν i|) atTop (𝓝 0)) :
    μ.map F = gaussianReal b (2 * Real.toNNReal (t-s)) := by
  apply closedLine_measure_eq_of_cos_tests
  intro k θ
  let ψ : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun z => Real.cos (k*z-θ),by fun_prop⟩ 2 (fun x y => by
      change dist (Real.cos (k*x-θ)) (Real.cos (k*y-θ)) ≤ 2
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [Real.cos_le_one (k*x-θ),Real.neg_one_le_cos (k*x-θ),
        Real.cos_le_one (k*y-θ),Real.neg_one_le_cos (k*y-θ)])
  rw [integral_map hF (by fun_prop),← closedLineHeatMode_eq_gaussian hst]
  have spatial : Continuous (closedLineHeatMode s k θ t) := by unfold closedLineHeatMode; fun_prop
  have l := ((spatial.tendsto b).comp ha).sub (tests ψ)
  have l' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp l.abs
  have small := good k θ
  simp only [← closedLineHeatMode_eq_gaussian hst] at small
  have zero := tendsto_nhds_unique l' small
  apply sub_eq_zero.mp
  have nn := ENNReal.ofReal_eq_zero.mp zero
  change |closedLineHeatMode s k θ t b - ∫ x, ψ (F x) ∂μ| ≤ 0 at nn
  have same := sub_eq_zero.mp (abs_nonpos_iff.mp nn)
  exact sub_eq_zero.mpr same.symm

end RicciFlow.VolumeDichotomy
