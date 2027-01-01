/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelTimeFields
import RicciFlow.HeatTensors.KernelPoissonInverse

/-! The existing normalized heat potential with both times varying, and its
actual augmented weighted Poisson equation. -/

noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (hSR : ∀ r ∈ Ioo a b, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g r) y V V ≤ deriv (fun t => (g t).inner y V V) r)

/-- The original normalized potential in a source coordinate direction.
Off the valid heat-time domain its value is set to zero. -/
def kernelPotentialTimeChart (p : M) (v : E) (q : (ℝ × ℝ) × E) : C^∞⟮I, M; ℝ⟯ :=
  if h : a ≤ q.1.1 ∧ q.1.1 < q.1.2 ∧ q.1.2 ≤ b then
    kernelPotential hK h.1 h.2.1 h.2.2 hg
      (fun r hr => hSR r ⟨lt_of_le_of_lt h.1 hr.1, lt_of_lt_of_le hr.2 h.2.2⟩)
      ((extChartAt I p).symm q.2)
      (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm q.2)) else 0

/-- On valid times this family is exactly the previously constructed potential. -/
theorem kernelPotentialTimeChart_eq (p : M) (v : E) (q : (ℝ × ℝ) × E)
    (hq : a ≤ q.1.1 ∧ q.1.1 < q.1.2 ∧ q.1.2 ≤ b) :
    kernelPotentialTimeChart hK hg hSR p v q =
      kernelPotential hK hq.1 hq.2.1 hq.2.2 hg
        (fun r hr => hSR r ⟨lt_of_le_of_lt hq.1 hr.1, lt_of_lt_of_le hr.2 hq.2.2⟩)
        ((extChartAt I p).symm q.2)
        (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm q.2)) := by
  rw [kernelPotentialTimeChart, dite_eq_left hq]

/-- The original potential satisfies the augmented equation, with its mean
term equal to zero and its datum equal to the actual source score. -/
theorem kernelPotentialTimeChart_equation (p : M) (v : E) (q : (ℝ × ℝ) × E)
    (hq : a ≤ q.1.1 ∧ q.1.1 < q.1.2 ∧ q.1.2 ≤ b) :
    positiveWeightedLaplacianLinear (g q.1.1) (kernelLogWeightTimeChart hK p q)
        (kernelPotentialTimeChart hK hg hSR p v q) +
      (∫ y, expNegDensity (kernelLogWeightTimeChart hK p q) y *
        kernelPotentialTimeChart hK hg hSR p v q y
        ∂riemannianVolumeMeasure I M (g q.1.1)) • 1 = kernelScoreTimeChart hK p v q := by
  rw [kernelPotentialTimeChart_eq hK hg hSR p v q hq,
    kernelLogWeightTimeChart_eq hK p q hq]
  let hs := fun r (hr : r ∈ Ioo q.1.1 q.1.2) =>
    hSR r ⟨lt_of_le_of_lt hq.1 hr.1, lt_of_lt_of_le hr.2 hq.2.2⟩
  let x := (extChartAt I p).symm q.2
  let w := TensorLieDeriv.tangentConstInChart (I := I) p v x
  have hm : (∫ y, expNegDensity (kernelLogWeight hK hq.1 hq.2.1 hq.2.2 x) y *
      kernelPotential hK hq.1 hq.2.1 hq.2.2 hg hs x w y
      ∂riemannianVolumeMeasure I M (g q.1.1)) = 0 := by
    rw [← kernelDensity_eq_expNeg, ← integral_kernel_weightedVolume,
      weightedVolume_kernelLogWeight]
    exact kernelPotential_centered hK hq.1 hq.2.1 hq.2.2 hg hs x w
  rw [hm, zero_smul, add_zero]
  ext y
  rw [kernelScoreTimeChart_apply hK p v q hq]
  exact positiveWeightedLaplacian_kernelPotential hK hq.1 hq.2.1 hq.2.2 hg hs x w y

end RicciFlow.HeatTensors
