/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# A marginal of a conditional product

Discarding the first coordinate commutes with attaching a kernel that depends
only on the second coordinate. This is the marginal identity used for gluing.
-/

open ProbabilityTheory

namespace MeasureTheory.Measure

/-- The last two coordinates of a conditional product depend only on the
second marginal of its initial measure. -/
theorem map_compProd_prodMkLeft
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure (X × Y)) [SFinite μ] (κ : Kernel Y Z) [IsSFiniteKernel κ] :
    (μ.compProd (κ.prodMkLeft X)).map (fun p => (p.1.2, p.2)) =
      μ.snd.compProd κ := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.compProd_apply (hs.preimage (by fun_prop)), Measure.compProd_apply hs]
  simp only [Kernel.prodMkLeft_apply]
  exact (lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd).symm

end MeasureTheory.Measure
