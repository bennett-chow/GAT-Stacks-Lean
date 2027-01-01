/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.MovingTestLimit
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCompletion
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts

/-!
# The original weighted terminal mass law

The exact moving-test consumer law follows from the original kernel contract:
positivity, mass one, continuity of the density and the earlier delta law.
The weights remain merely measurable and eventually bounded, with only a
joint limit at the terminal pole. No Gaussian estimate is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every original evolving kernel satisfies the exact original weighted
terminal mass law, in the general normed model and without extra coefficient
regularity, Gaussian bounds, or continuity of the moving measurable tests. -/
theorem IsEvolvingHeatKernel.weightedTerminalMassLaw
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) : Pseudolocality.WeightedTerminalMassLaw g K a b := by
  intro T hT p w w₀ hw hb hl
  let L := 𝓝[Ioc (0 : ℝ) (T - a)] 0
  let μ := fun τ => sliceVolume g (T - τ)
  let ρ := fun τ y => K p T y (T - τ)
  let : ∀ τ, IsFiniteMeasure (μ τ) := fun τ =>
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g (T - τ))
  have hd (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) (T - a)) : a ≤ T - τ ∧ T - τ < T :=
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hρ : ∀ᶠ τ in L, Continuous (ρ τ) ∧ (∀ y, 0 ≤ ρ τ y) ∧ (∫ y, ρ τ y ∂μ τ) = 1 := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hdt := hd τ hτ
    exact ⟨(hK.classicalCore.continuousPoles (T - τ) T hdt.1 hdt.2 hT.2).comp
      (continuous_id.prodMk continuous_const),
      fun y => (hK.positive (T - τ) T hdt.1 hdt.2 hT.2 p y).le,
      hK.mass (T - τ) T hdt.1 hdt.2 hT.2 p⟩
  have htime : Tendsto (fun τ : ℝ => T - τ) L (𝓝[Ico a T] T) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hh : Tendsto (fun τ : ℝ => T - τ) (𝓝 0) (𝓝 (T - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      simpa only [sub_zero] using hh.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact hd τ hτ
  have hδ (φ : M → ℝ) (hφ : Continuous φ) :
      Tendsto (fun τ => ∫ y, ρ τ y * φ y ∂μ τ) L (𝓝 (φ p)) :=
    (hK.weakEarlier T hT p φ hφ).comp htime
  have hwm : ∀ᶠ τ in L, Measurable (w τ) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact hw τ hτ
  have hlim : Tendsto (Function.uncurry w) (L ×ˢ 𝓝 p) (𝓝 w₀) := by
    simpa only [nhdsWithin_prod_eq, nhdsWithin_univ] using hl
  exact tendsto_integral_moving_test L μ ρ p hρ hδ w w₀ hwm hb hlim

end RicciFlow.Analysis.Heat.Evolving
