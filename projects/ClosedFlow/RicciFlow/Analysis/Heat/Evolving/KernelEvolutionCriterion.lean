/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Kernel
import RicciFlow.Analysis.Heat.Evolving.KernelDensityCongr
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import RicciFlow.Analysis.IntegralKernel.ContinuousPairing

/-! # Characterizing the full kernel by its actual continuous-data evolution

The canonical existence theorem supplies a comparison kernel. Uniqueness
of continuous-data heat solutions identifies the candidate density on the
physical domain, and locality transfers every original kernel field.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A candidate continuous in the earlier spatial variable whose actual
integral evolution solves every continuous initial datum satisfies the
full original kernel contract, including joint local smoothness.
Positivity, mass, composition, adjoint equations and weak diagonal laws
are derived from canonical uniqueness, not supplied as extra hypotheses. -/
theorem isEvolvingHeatKernel_of_continuousEarlier_of_solvesContinuousData
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b)
    (hcontinuous : ∀ s t, a ≤ s → s < t → t ≤ b →
      ∀ x, Continuous (fun y => K x t y s))
    (hsolves : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ →
      IsHeatSolution g s b φ (kernelEvolution g K s φ)) : IsEvolvingHeatKernel g a b K := by
  obtain ⟨L, hL, _⟩ := exists_unique_evolving_heat_kernel a b hab g hg
  apply hL.congr_kernel
  intro z hz
  obtain ⟨⟨t, x⟩, s, y⟩ := z
  have hs : s ∈ Ico a b := ⟨hz.1, hz.2.1.trans_le hz.2.2⟩
  let μ := sliceVolume g s
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g s)
  have hc : Continuous (fun v => K x t v s) :=
    hcontinuous s t hz.1 hz.2.1 hz.2.2 x
  have hcL : Continuous (fun v => L x t v s) :=
    (hL.smooth.contMDiff_spatial hz.1 hz.2.1 hz.2.2).continuous.comp
      (continuous_const.prodMk continuous_id)
  apply congrFun (eq_of_continuous_pairings μ hc hcL ?_) y
  intro φ hφ
  have he := hL.uniqueContinuousData s hs φ hφ _ (hsolves s hs φ hφ)
    t ⟨hz.2.1.le, hz.2.2⟩ x
  simpa only [kernelEvolution, ite_eq_right hz.2.1.ne'] using he

end RicciFlow.Analysis.Heat.Evolving
