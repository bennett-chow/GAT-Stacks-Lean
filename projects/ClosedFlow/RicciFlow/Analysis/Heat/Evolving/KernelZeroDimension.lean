/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelConnected
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import RicciFlow.Geometry.Measure.ZeroDimension

/-!
# Supplied heat kernels in dimension zero

The full original kernel contract forces its admitted positive-gap values to
be one. Its actual conjugate measure is Dirac, including the equal-time branch.
These implications do not construct a heat kernel.
-/

set_option autoImplicit false
noncomputable section

open Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A full supplied zero-dimensional kernel has value one at every admitted strict pair. -/
theorem IsEvolvingHeatKernel.eq_one_of_finrank_eq_zero_of_compactSpace
    (hn : Module.finrank ℝ E = 0)
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
    K x t y s = 1 := by
  let : PreconnectedSpace M := hK.preconnectedSpace (has.trans_lt (hst.trans_le htb))
  have hm := hK.mass s t has hst htb x
  rw [sliceVolume, riemannianVolumeMeasure_eq_dirac_of_finrank_eq_zero hn (g s) y,
    integral_dirac] at hm
  exact hm

/-- The original conjugate measure is Dirac, including equal time. -/
theorem IsEvolvingHeatKernel.conjugateKernelMeasure_eq_dirac_of_finrank_eq_zero
    (hn : Module.finrank ℝ E = 0)
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M) :
    conjugateKernelMeasure g K t x s = Measure.dirac x := by
  rcases hst.eq_or_lt with he | hlt
  · subst t
    exact conjugateKernelMeasure_self g K s x
  · let : PreconnectedSpace M := hK.preconnectedSpace (has.trans_lt (hlt.trans_le htb))
    rw [conjugateKernelMeasure_of_lt g K hlt]
    simp only [hK.eq_one_of_finrank_eq_zero_of_compactSpace hn has hlt htb, ENNReal.ofReal_one,
      withDensity_const, one_smul, sliceVolume,
      riemannianVolumeMeasure_eq_dirac_of_finrank_eq_zero hn (g s) x]

end RicciFlow.Analysis.Heat.Evolving
