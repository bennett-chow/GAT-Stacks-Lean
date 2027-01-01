/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Variance.CenterTransport
import RicciFlow.Bamler.Transport.Neighborhoods

/-!
# Transport upper bounds through two actual centers

The Wasserstein triangle through two Dirac probabilities controls the
transport separation by the centers' distance and their two root budgets.
This is the direction needed to deduce spatial center separation from a
transport packing. Different terminal times and both Dirac faces are kept.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Transport

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual transport is bounded above by the distance between two actual
source-slice centers and their root budgets. No flow-law inequality is needed
once the same-kernel centers are supplied. -/
theorem distanceAt_le_center_dist_add
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (p q : SlabPoint M a b)
    (has : a ≤ s) (hsp : s ≤ p.2.1) (hsq : s ≤ q.2.1)
    {z w : M} (hz : IsHnCenter g K p.1 p.2.1 s z)
    (hw : IsHnCenter g K q.1 q.2.1 s w) :
    distanceAt g K hK p q has hsp hsq ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (p.2.1 - s)) +
        (riemannianEDistOf (g s) z w).toReal +
        Real.sqrt (Hn (Module.finrank ℝ E) * (q.2.1 - s)) := by
  let μ := conjugateKernelProbability g K hK has hsp p.2.2.2 p.1
  let ν := conjugateKernelProbability g K hK has hsq q.2.2.2 q.1
  have h₁ := riemannianWassersteinOne_toReal_triangle (g s)
    μ (Measure.dirac z).toProbabilityMeasure ν
  have h₂ := riemannianWassersteinOne_toReal_triangle (g s)
    (Measure.dirac z).toProbabilityMeasure (Measure.dirac w).toProbabilityMeasure ν
  rw [riemannianWassersteinOne_comm (g s) μ (Measure.dirac z).toProbabilityMeasure] at h₁
  rw [riemannianWassersteinOne_dirac_dirac] at h₂
  have hp := hz.wassersteinOne_dirac_le hK has p.2.2.2
  have hq := hw.wassersteinOne_dirac_le hK has q.2.2.2
  have h := h₁.trans (add_le_add hp (h₂.trans (add_le_add le_rfl hq)))
  rw [add_assoc]
  exact h

end RicciFlow.Bamler.Transport
