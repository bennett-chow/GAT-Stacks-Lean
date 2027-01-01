/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplitting
import RicciFlow.Bamler.Structure.SplittingIntegral
import RicciFlow.Analysis.Parabolic.WithinHeatResidual

/-! # Actual real-integral bounds produce a weak splitting map

Smoothness is required only on the closed splitting band. Ordinary and
within time derivatives agree almost everywhere on that band, so no
regularity outside it is needed for the integral comparison.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The extended heat-error definition equals the finite real integral
with the source's ordinary derivative. Finiteness is derived from the
actual closed-band smoothness; endpoint derivative values do not matter. -/
theorem splittingHeatError_eq_ofReal_integral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ)) :
    splittingHeatError g K T ε r p u = ENNReal.ofReal (r⁻¹ *
      ∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
        ∫ x, |deriv (fun s => u s x) t - sliceLaplacian g t (u t) x|
          ∂conjugateKernelMeasure g K T p t) := by
  let J := Icc (splittingStart T ε r) (splittingEnd T ε r)
  let F := fun t x => |derivWithin (fun s => u s x) J t - sliceLaplacian g t (u t) x|
  obtain ⟨hsd, hdT⟩ := splitting_time_order (T := T) hε₀ hε₁ hr
  have hJ : J ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (hJ.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hFc : ContinuousOn (Function.uncurry F) (J ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd) hmetric hu).continuousOn.abs
  have hFi (t : ℝ) (ht : t ∈ J) : Integrable (F t) (conjugateKernelMeasure g K T p t) := by
    let := hK.isProbabilityMeasure_conjugate (hJ ht).1 (hJ ht).2 hTb p
    have hc : Continuous (F t) := continuousOn_univ.mp (ContinuousOn.uncurry_left t ht hFc)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans hdT)) hTb p hJ F hFc
  have hi := hmean.integrableOn_Icc (μ := volume)
  have hnn : ∀ t, 0 ≤ ∫ x, F t x ∂conjugateKernelMeasure g K T p t :=
    fun t => integral_nonneg (fun x => abs_nonneg _)
  have hreal : (∫ t in J, ∫ x, F t x ∂conjugateKernelMeasure g K T p t) =
      ∫ t in J, ∫ x, |deriv (fun s => u s x) t - sliceLaplacian g t (u t) x|
        ∂conjugateKernelMeasure g K T p t := by
    apply integral_congr_ae
    filter_upwards [RicciFlow.Analysis.Calculus.eventually_deriv_eq_derivWithin_Icc u
      (splittingStart T ε r) (splittingEnd T ε r)] with t ht
    apply integral_congr_ae
    filter_upwards with x
    rw [ht x]
  unfold splittingHeatError
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  congr 1
  calc
    _ = ∫⁻ t in J, ENNReal.ofReal (∫ x, F t x ∂conjugateKernelMeasure g K T p t) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact (ofReal_integral_eq_lintegral_ofReal (hFi t ht)
        (Filter.Eventually.of_forall (fun x => abs_nonneg _))).symm
    _ = ENNReal.ofReal (∫ t in J, ∫ x, F t x ∂conjugateKernelMeasure g K T p t) :=
      (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnn)).symm
    _ = _ := congrArg ENNReal.ofReal hreal

/-- The source's two finite real-integral estimates give the exact weak
splitting contract, with no centering requirement. -/
theorem isWeakSplittingMap_of_integral_bounds
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (p : M) {k : ℕ}
    (y : Fin k → ℝ → M → ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ))
    (hheat : ∀ i, r⁻¹ *
      (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
        ∫ x, |deriv (fun s => y i s x) t - sliceLaplacian g t (y i t) x|
          ∂conjugateKernelMeasure g K T p t) ≤ ε)
    (hgram : ∀ i j, r⁻¹ ^ 2 *
      (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
        ∫ x, |(g t).inner x (gradientFun (g t) (y i t) x)
          (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)|
          ∂conjugateKernelMeasure g K T p t) ≤ ε) :
    IsWeakSplittingMap g K T ε r p y := by
  refine ⟨hy, ?_, ?_⟩
  · intro i
    rw [splittingHeatError_eq_ofReal_integral hK hg has hTb hε₀ hε₁ hr p (y i) (hy i)]
    exact ENNReal.ofReal_le_ofReal (hheat i)
  · intro i j
    rw [splittingGramError_eq_ofReal_integral hK hg has hTb hε₀ hε₁ hr p y hy i j]
    exact ENNReal.ofReal_le_ofReal (hgram i j)

end RicciFlow.Bamler.Structure
