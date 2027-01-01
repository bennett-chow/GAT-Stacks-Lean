/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineFourierIdentification
import RicciFlow.VolumeDichotomy.ClosedLineHeatModes
import RicciFlow.Bamler.MetricFlow.HeatFlow

/-! # Extension of the Gaussian height law to every metric pole -/
noncomputable section
open Function Set MeasureTheory ProbabilityTheory Bamler
open scoped Topology BoundedContinuousFunction
namespace RicciFlow.VolumeDichotomy

/-- For continuous slice heights, a Gaussian transition law on any dense set of later
poles identifies the earlier height law at every later pole, including singular ones. -/
theorem closedLine_gaussian_law_of_dense_poles {I : Set ℝ} (F : MetricFlow I)
    (s t : I) (hst : s ≤ t) (h : F.Slice s → ℝ) (b : F.Slice t → ℝ)
    (hc : Continuous h) (bc : Continuous b) {V : Type*} (e : V → F.Slice t) (he : DenseRange e)
    (rows : ∀ x, (F.kernel s t hst (e x)).map h =
      gaussianReal (b (e x)) (2 * Real.toNNReal ((t : ℝ) - s))) :
    ∀ p, (F.kernel s t hst p).map h = gaussianReal (b p) (2 * Real.toNNReal ((t : ℝ) - s)) := by
  intro p
  apply closedLine_measure_eq_of_cos_tests
  intro k θ
  let ψ : F.Slice s →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun z => Real.cos (k*h z-θ),by fun_prop⟩ 2 fun x y => by
      change dist (Real.cos (k*h x-θ)) (Real.cos (k*h y-θ)) ≤ 2
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [Real.cos_le_one (k*h x-θ),Real.neg_one_le_cos (k*h x-θ),
        Real.cos_le_one (k*h y-θ),Real.neg_one_le_cos (k*h y-θ)]
  let H (p : F.Slice t) := ∫ y, ψ y ∂F.kernel s t hst p
  have cH : Continuous H :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction ψ).comp
      (F.continuous_kernelProbability s t hst)
  have cG : Continuous (fun z => closedLineHeatMode s k θ t (b z)) := by
    unfold closedLineHeatMode; fun_prop
  have eqn := he.equalizer cH cG (funext fun x => by
    change (∫ y, Real.cos (k*h y-θ) ∂F.kernel s t hst (e x)) = closedLineHeatMode s k θ t (b (e x))
    rw [closedLineHeatMode_eq_gaussian hst,← rows x,
      integral_map hc.measurable.aemeasurable (by fun_prop)])
  rw [integral_map hc.measurable.aemeasurable (by fun_prop),← closedLineHeatMode_eq_gaussian hst]
  exact congrFun eqn p

end RicciFlow.VolumeDichotomy
