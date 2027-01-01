/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingErrorBounds
import RicciFlow.Analysis.Heat.Evolving.HeatResidualRestriction
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity

/-! # Actual weak splitting errors on an arbitrary contained time band -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual weak coordinate retains its heat-error budget on any
contained closed band, using that smaller band's own within derivatives. -/
theorem IsWeakSplittingMap.heat_integral_le_subband
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T ε r s d : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r)
    (hstart : splittingStart T ε r ≤ s) (hsd : s ≤ d) (hend : d ≤ splittingEnd T ε r)
    {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsWeakSplittingMap g K T ε r p y) (i : Fin k) :
    (∫ t in s..d, ∫ x,
      |derivWithin (fun q => y i q x) (Icc s d) t -
        sliceLaplacian g t (y i t) x| ∂conjugateKernelMeasure g K T p t) ≤ ε * r := by
  have hmono := integral_abs_heat_residualWithin_mono_subband hK hg has hstart hsd hend
    (splitting_time_order (T := T) hε₀ hε₁ hr).2 hTb p (y i) (hy.smooth i)
  exact hmono.trans (hy.heat_integral_le hK hg has hTb hε₀ hε₁ hr i)

/-- Every weak Gram entry retains its original absolute-error budget
on a contained band. Integrability comes from the original smooth map. -/
theorem IsWeakSplittingMap.gram_integral_le_subband
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T ε r s d : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r)
    (hstart : splittingStart T ε r ≤ s) (hsd : s ≤ d) (hend : d ≤ splittingEnd T ε r)
    {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsWeakSplittingMap g K T ε r p y) (i j : Fin k) :
    (∫ t in s..d, ∫ x,
      |(g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
        (if i = j then 1 else 0)| ∂conjugateKernelMeasure g K T p t) ≤ ε * r ^ 2 := by
  let F := fun t x => |(g t).inner x (gradientFun (g t) (y i t) x)
    (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)|
  obtain ⟨horder, hterminal⟩ := splitting_time_order (T := T) hε₀ hε₁ hr
  have htime : Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆ Icc a T :=
    fun t ht => ⟨has.trans ht.1, ht.2.trans hterminal.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hFc : ContinuousOn (Function.uncurry F)
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ) :=
    ((gradient_pairing_continuousOn_family g hmetric (y i) (y j)
      (hy.smooth i) (hy.smooth j)).sub continuousOn_const).abs
  have hi : IntervalIntegrable
      (fun t => ∫ x, F t x ∂conjugateKernelMeasure g K T p t) volume
      (splittingStart T ε r) (splittingEnd T ε r) :=
    (hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (horder.trans hterminal))
      hTb p htime F hFc).intervalIntegrable_of_Icc horder.le
  have hmono := intervalIntegral.integral_mono_interval hstart hsd hend
    (Filter.Eventually.of_forall (fun t => integral_nonneg (fun x => abs_nonneg _))) hi
  exact hmono.trans (hy.gram_integral_le hK hg has hTb hε₀ hε₁ hr i j)

end RicciFlow.Bamler.Structure
