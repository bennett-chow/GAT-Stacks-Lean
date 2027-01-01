/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelEvolutionOrder
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Stability of actual heat-semigroup deviation under uniform regularization -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A uniform ordered regularization changes the integrated actual
semigroup deviation by at most its error times the later-band length.
No smoothness or PDE for the unregularized test is assumed. -/
theorem conjugate_deviation_band_le_regularized_add_error
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s c d T ε : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s < d) (hsc : s ≤ c) (hcd : c ≤ d)
    (hdT : d < T) (hTb : T ≤ b) (p : M) (u v : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ))
    (herror : ∀ t ∈ Icc s d, ∀ x, v t x - u t x ∈ Icc (0 : ℝ) ε) :
    (∫ t in c..d, ∫ x, |u t x - kernelEvolution g K s (u s) t x|
      ∂conjugateKernelMeasure g K T p t) ≤
      (∫ t in c..d, ∫ x, |v t x - kernelEvolution g K s (v s) t x|
        ∂conjugateKernelMeasure g K T p t) + ε * (d - c) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let Pu := kernelEvolution g K s (u s)
  let Pv := kernelEvolution g K s (v s)
  let F := fun t x => |u t x - Pu t x|
  let G := fun t x => |v t x - Pv t x|
  have hsb : s < b := hsd.trans (hdT.trans_le hTb)
  have hus := continuousOn_univ.mp (hu.uncurry_left s (left_mem_Icc.mpr hsd.le))
  have hvs := continuousOn_univ.mp (hv.uncurry_left s (left_mem_Icc.mpr hsd.le))
  have hPu := hK.solvesContinuousData s ⟨has, hsb⟩ (u s) hus
  have hPv := hK.solvesContinuousData s ⟨has, hsb⟩ (v s) hvs
  have hF : ContinuousOn (Function.uncurry F) (Icc c d ×ˢ univ) :=
    ((hu.mono (prod_mono (Icc_subset_Icc hsc le_rfl) Subset.rfl)).sub
      (hPu.continuous.mono (prod_mono
        (Icc_subset_Icc hsc (hdT.le.trans hTb)) Subset.rfl))).abs
  have hG : ContinuousOn (Function.uncurry G) (Icc c d ×ˢ univ) :=
    ((hv.mono (prod_mono (Icc_subset_Icc hsc le_rfl) Subset.rfl)).sub
      (hPv.continuous.mono (prod_mono
        (Icc_subset_Icc hsc (hdT.le.trans hTb)) Subset.rfl))).abs
  have htime : Icc c d ⊆ Icc a T := Icc_subset_Icc (has.trans hsc) hdT.le
  have haT := has.trans_lt (hsd.trans hdT)
  have hFc := hK.continuousOn_conjugate_moving_integral hg haT hTb p htime F hF
  have hGc := hK.continuousOn_conjugate_moving_integral hg haT hTb p htime G hG
  have hpoint (t : ℝ) (ht : t ∈ Icc c d) :
      (∫ x, F t x ∂ν t) ≤ (∫ x, G t x ∂ν t) + ε := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (htime ht).1 (htime ht).2 hTb p
    have hiF := (continuousOn_univ.mp (hF.uncurry_left t ht)).integrable_of_hasCompactSupport
      (μ := ν t) (HasCompactSupport.of_compactSpace _)
    have hiG := (continuousOn_univ.mp (hG.uncurry_left t ht)).integrable_of_hasCompactSupport
      (μ := ν t) (HasCompactSupport.of_compactSpace _)
    have hh := integral_mono hiF (hiG.add (integrable_const (μ := ν t) ε)) (fun x => by
      have he := kernelEvolution_sub_mem_Icc_of_sub_mem_Icc hK has (hsc.trans ht.1)
        (ht.2.trans (hdT.le.trans hTb)) hus hvs
        (herror s (left_mem_Icc.mpr hsd.le)) x
      have hc := herror t ⟨hsc.trans ht.1, ht.2⟩ x
      change Pv t x - Pu t x ∈ Icc (0 : ℝ) ε at he
      have hdiff : |(u t x - Pu t x) - (v t x - Pv t x)| ≤ ε := by
        apply abs_le.mpr
        constructor <;> linarith only [hc.1, hc.2, he.1, he.2]
      change |u t x - Pu t x| ≤ |v t x - Pv t x| + ε
      calc
        _ = |((u t x - Pu t x) - (v t x - Pv t x)) + (v t x - Pv t x)| := by
          congr 1
          ring
        _ ≤ |(u t x - Pu t x) - (v t x - Pv t x)| + |v t x - Pv t x| := abs_add_le _ _
        _ ≤ _ := by linarith only [hdiff])
    have hadd := integral_add hiG (integrable_const (μ := ν t) ε)
    change (∫ x, G t x + ε ∂ν t) = (∫ x, G t x ∂ν t) + (∫ _, ε ∂ν t) at hadd
    change (∫ x, F t x ∂ν t) ≤ ∫ x, G t x + ε ∂ν t at hh
    rw [hadd] at hh
    simpa only [integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, one_mul] using hh
  have hh := intervalIntegral.integral_mono_on hcd
    (hFc.intervalIntegrable_of_Icc (μ := volume) hcd)
    ((hGc.intervalIntegrable_of_Icc (μ := volume) hcd).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add (hGc.intervalIntegrable_of_Icc (μ := volume) hcd)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hh
  simpa only [mul_comm] using hh
end RicciFlow.Analysis.Heat.Evolving
