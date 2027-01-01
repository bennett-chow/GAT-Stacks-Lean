/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.SetProbability
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The forward mass of an actual conjugate-kernel set probability

Fubini identifies the later-volume integral of a source-set probability
with the source-volume integral of the same kernel's forward column mass.
Compact joint kernel continuity supplies product integrability, even
though the measurable set need not have a continuous indicator.
At equal times the actual transition is Dirac, and its set mass is exact.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

/-- The later-volume mass of an actual source-set probability is exactly
the source-volume integral of the same kernel's forward column mass.
Both outer slab endpoints are allowed at a strictly positive gap. -/
theorem IsEvolvingHeatKernel.integral_conjugateKernelMeasure_real
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {Ω : Set M} (hΩ : MeasurableSet Ω) :
    (∫ x, (conjugateKernelMeasure g K t x s).real Ω ∂sliceVolume g t) =
      ∫ y in Ω, (∫ x, K x t y s ∂sliceVolume g t) ∂sliceVolume g s := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hc : Continuous (fun p : M × M => K p.1 t p.2 s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous
  have hi : Integrable (fun p : M × M => K p.1 t p.2 s)
      ((sliceVolume g t).prod ((sliceVolume g s).restrict Ω)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ x, ∫ y in Ω, K x t y s ∂sliceVolume g s ∂sliceVolume g t := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        conjugateKernelMeasure_real_eq_setIntegral hK has hst htb x hΩ
    _ = _ := integral_integral_swap hi

/-- The equal-time Dirac transition has exactly the volume of the source
set as its integrated set probability. No kernel contract is needed at
this endpoint, since equal-time values of the total function are unused. -/
theorem integral_conjugateKernelMeasure_real_self
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (s : ℝ)
    {Ω : Set M} (hΩ : MeasurableSet Ω) :
    (∫ x, (conjugateKernelMeasure g K s x s).real Ω ∂sliceVolume g s) =
      (sliceVolume g s).real Ω := by
  simp_rw [conjugateKernelMeasure_self, Measure.dirac_real_apply]
  exact integral_indicator_one hΩ

end RicciFlow.Analysis.Heat.Evolving
