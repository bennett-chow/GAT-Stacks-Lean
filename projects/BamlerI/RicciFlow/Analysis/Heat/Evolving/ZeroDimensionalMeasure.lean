/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ZeroDimensional
import RicciFlow.Analysis.Heat.Evolving.KernelConnected
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-!
# The actual zero-dimensional conjugate measure

The full kernel produces preconnectedness at positive duration. Its actual
source density and Riemannian volume then identify the conjugate measure
with the unit Dirac measure. Equal duration uses the existing explicit
Dirac convention and imposes no condition on kernel diagonal values.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Geometry.Measure
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In dimension zero the actual conjugate measure of any full kernel is
Dirac, including both outer slab faces and the explicit equal-time case.
No connectedness or preconnectedness premise is added. -/
theorem conjugateKernelMeasure_eq_dirac_of_finrank_eq_zero
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hn : Module.finrank ℝ E = 0)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M) :
    conjugateKernelMeasure g K t x s = Measure.dirac x := by
  rcases hst.eq_or_lt with he | hlt
  · subst t
    exact conjugateKernelMeasure_self g K s x
  · let : PreconnectedSpace M := hK.preconnectedSpace (has.trans_lt (hlt.trans_le htb))
    rw [conjugateKernelMeasure_of_lt g K hlt]
    have hd : (fun y => ENNReal.ofReal (K x t y s)) = (1 : M → ℝ≥0∞) := by
      funext y
      rw [hK.eq_one_of_finrank_eq_zero hn has hlt htb x y, ENNReal.ofReal_one]
      rfl
    rw [hd, withDensity_one]
    exact riemannianVolumeMeasure_eq_dirac_of_finrank_eq_zero (g s) hn x

end RicciFlow.Analysis.Heat.Evolving
