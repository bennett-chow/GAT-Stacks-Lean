/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularKernelCore
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # A distinguished exhaustion controls every ordinary row at positive separation -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u

/-- One sequence of exceptional sets small for the distinguished conjugate heat
measure is small for each ordinary row with this earlier slice. The sets may
vary with the index without nesting; the later pole can be singular. -/
theorem closedKernel_loss_tends_to_zero_of_distinguished_loss {I : Set ℝ} (F : MetricFlow.{u} I)
    (m : F.ConjugateHeatFlow) (s t : I) (hst : s < t) (x : F.Slice t) {ι : Type*}
    {l : Filter ι} (S : ι → Set (F.Slice s))
    (loss : Tendsto (fun i => (m.probability s : Measure (F.Slice s)) (S i)) l (𝓝 0)) :
    Tendsto (fun i => F.kernel s t hst.le x (S i)) l (𝓝 0) := by
  let μ := F.kernel s t hst.le x
  let ν : Measure (F.Slice s) := m.probability s
  let : IsProbabilityMeasure μ := (F.kernelProbability s t hst.le x).property
  let : IsProbabilityMeasure ν := (m.probability s).property
  have hμν : μ ≪ ν := original_kernel_absolutelyContinuous_conjugate F m s t hst x
  have finite : (∫⁻ y, μ.rnDeriv ν y ∂ν) ≠ ∞ := by
    rw [Measure.lintegral_rnDeriv hμν]
    exact measure_ne_top _ _
  have h := tendsto_setLIntegral_zero (f := μ.rnDeriv ν) (s := S) finite loss
  simpa only [Measure.setLIntegral_rnDeriv hμν] using h

end RicciFlow.VolumeDichotomy
