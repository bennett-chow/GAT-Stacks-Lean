/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedPerelman

/-! # The actual kernel measure is the canonical weighted measure

The normalized logarithmic potential gives equality of measures at every positive
time gap, including both outer slab faces. No Ricci equation is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
  DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At a strict positive gap the original conjugate kernel measure equals the
canonical measure of the actual kernel potential, on the original metric slice. -/
theorem conjugateKernelMeasure_eq_perelmanWeightedMeasure
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (p : M) :
    conjugateKernelMeasure g K T p s =
      perelmanWeightedMeasure (riemannianVolumeMeasure I M (g s)) (Module.finrank ℝ E)
        (T - s) (kernelPotential g K s T p) := by
  have hd := density_potential (Module.finrank ℝ E) (fun x => K p T x s)
    (sub_pos.mpr hsT) (hK.positive s T has hsT hTb p)
  rw [perelmanPotential_eq_kernelPotential hK has hsT hTb p] at hd
  rw [conjugateKernelMeasure_of_lt g K hsT]
  simp only [perelmanWeightedMeasure, hd, sliceVolume]

end RicciFlow.Bamler.Entropy
