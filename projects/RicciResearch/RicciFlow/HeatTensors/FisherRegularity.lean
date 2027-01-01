/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.Calculus
import RicciFlow.MeasureTheory.Information.FisherRegularity

/-! # Source regularity of the actual heat-kernel Fisher tensor -/

noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
open scoped ContDiff Manifold

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At every fixed positive time gap, the actual normalized Fisher tensor has
smooth source-coordinate coefficients. The target measure is kept fixed. -/
theorem kernelFisherForm_contDiffOn_chart
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (p : M) (v w : E) :
    ContDiffOn ℝ ∞ (fun z => kernelFisherForm hK has hst htb ((extChartAt I p).symm z)
      (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm z))
      (TensorLieDeriv.tangentConstInChart p w ((extChartAt I p).symm z)))
      (extChartAt I p).target := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : IsFiniteMeasure (sliceVolume g s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  have h := contDiffOn_manifoldDensityFisher_chart (sliceVolume g s)
    (fun z y => K z t y s) (hK.smooth.contMDiff_spatial has hst htb)
    (hK.positive s t has hst htb) p v w
  exact h.const_smul (2 * (t-s))

end RicciFlow.HeatTensors
