/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.SetMass
import RicciFlow.Analysis.Heat.Evolving.AdjointTerminalProbability
import RicciFlow.Bamler.Kernel.ForwardMass

/-!
# Forward set mass for the actual Ricci-flow kernel

The actual forward column-mass estimate integrates over every measurable
source set. The resulting bound includes equal time through the actual
Dirac transition. Its scalar lower bound is required only at the source
slice, and may have either sign.

This supplies an actual-Ricci-flow dependency for Bamler I's Section 9.
It does not extend the result to the source's broader super-Ricci setting.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

/-- The integrated actual source-set probability is bounded by the source
volume times the signed-scalar exponential. This holds on the full closed
time range, including the exact Dirac equality when `s = t`. No forward
mass estimate or indicator regularity is supplied as a premise. -/
theorem conjugateKernel_set_mass_le_exp_of_initial_scalar_lower
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t Rmin : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    {Ω : Set M} (hΩ : MeasurableSet Ω) :
    (∫ x, (conjugateKernelMeasure S.family.metric K t x s).real Ω
      ∂sliceVolume S.family.metric t) ≤
      Real.exp (-Rmin * (t - s)) * (sliceVolume S.family.metric s).real Ω := by
  rcases hst.eq_or_lt with he | hlt
  · subst t
    simpa only [sub_self, mul_zero, Real.exp_zero, one_mul] using
      (integral_conjugateKernelMeasure_real_self S.family.metric K s hΩ).le
  · rw [hK.integral_conjugateKernelMeasure_real has hlt htb hΩ]
    have hi : Integrable (fun y => ∫ x, K x t y s ∂sliceVolume S.family.metric t)
        (sliceVolume S.family.metric s) := by
      have hh := hK.integrable_adjointEvolution has hlt.le htb
        (v := fun _ => (1 : ℝ)) continuous_const
      change Integrable (fun y =>
        Pseudolocality.adjointEvolution S.family.metric K t (fun _ => (1 : ℝ)) s y)
        (sliceVolume S.family.metric s) at hh
      simpa only [Pseudolocality.adjointEvolution, ite_eq_right hlt.ne, mul_one] using hh
    calc
      _ ≤ ∫ _ in Ω, Real.exp (-Rmin * (t - s)) ∂sliceVolume S.family.metric s :=
        integral_mono hi.integrableOn (integrable_const _) fun y =>
          kernel_later_mass_le_exp_of_initial_scalar_lower S hS hK hg hflow hcarrier
            has hlt htb hR y
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]

end RicciFlow.Bamler
