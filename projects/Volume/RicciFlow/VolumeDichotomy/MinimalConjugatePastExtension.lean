/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalInnerKernelLimit
import Mathlib.Probability.Kernel.Basic

/-! # Extending strict-past kernels by the pole Dirac measure -/
noncomputable section
open Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Keep the prescribed strict-past rows and put the pole Dirac measure at
all nonnegative times. No stochasticity of the prescribed kernel is assumed. -/
def pastDiracKernel {X : Type*} [MeasurableSpace X] (κ : Kernel ℝ X) (x : X) : Kernel ℝ X :=
  Kernel.piecewise (measurableSet_Iio (a := (0 : ℝ))) κ (Kernel.const ℝ (Measure.dirac x))

theorem pastDiracKernel_apply_of_neg {X : Type*} [MeasurableSpace X]
    (κ : Kernel ℝ X) (x : X) {t : ℝ} (ht : t < 0) : pastDiracKernel κ x t = κ t := by
  simp [pastDiracKernel, Kernel.piecewise_apply, ht]

/-- Strict-past probability suffices for a Markov kernel on the whole line. -/
theorem pastDiracKernel_isMarkov {X : Type*} [MeasurableSpace X]
    (κ : Kernel ℝ X) (x : X) (hprob : ∀ t < 0, IsProbabilityMeasure (κ t)) :
    IsMarkovKernel (pastDiracKernel κ x) := by
  refine ⟨fun t => ?_⟩
  by_cases ht : t < 0
  · rw [pastDiracKernel_apply_of_neg κ x ht]
    exact hprob t ht
  · simpa [pastDiracKernel, Kernel.piecewise_apply, ht] using
      (inferInstance : IsProbabilityMeasure (Measure.dirac x))

section Geometry
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The minimal rescaled pole condition only uses strict-past original rows. -/
theorem HasMinimalRescaledPoleKernels.congr_past
    {hn : normalizedGradientRicciSoliton g f} {μ ν : M → ℝ → Measure M}
    (H : HasMinimalRescaledPoleKernels hn μ)
    (heq : ∀ x t, t < 0 → μ x t = ν x t) : HasMinimalRescaledPoleKernels hn ν := by
  intro q l h hq hl hh p
  obtain ⟨k, hk⟩ := H q l h hq hl hh p
  refine ⟨k, hk.fundamental, ?_, hk.minimal⟩
  intro s hs
  rw [hk.represents s hs]
  dsimp only [transportedPoleMeasure]
  rw [heq _ _ (div_neg_of_neg_of_pos (sub_neg.mpr hs.2) (sub_pos.mpr hh))]

/-- The pole-Dirac extension preserves all prescribed minimal rescaled rows. -/
theorem HasMinimalRescaledPoleKernels.pastDiracKernel
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (H : HasMinimalRescaledPoleKernels hn (fun x t => κ x t)) :
    HasMinimalRescaledPoleKernels hn (fun x t => pastDiracKernel (κ x) x t) :=
  H.congr_past fun x t ht => (pastDiracKernel_apply_of_neg (κ x) x (t := t) ht).symm

end Geometry
end RicciFlow.VolumeDichotomy
