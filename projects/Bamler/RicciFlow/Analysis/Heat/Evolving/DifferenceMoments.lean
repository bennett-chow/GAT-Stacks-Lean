/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # First and second moments of differences under moving kernels -/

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

/-- The absolute first moment of a difference is controlled by the
corresponding moments of both observables. All time integrability is derived. -/
theorem abs_sub_time_integrable_and_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u v : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let F := fun t => ∫ x, |u t x - v t x| ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ (∫ t in s..d, ∫ x, |u t x| ∂ν t) +
        (∫ t in s..d, ∫ x, |v t x| ∂ν t) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let U := fun t => ∫ x, |u t x| ∂ν t
  let V := fun t => ∫ x, |v t x| ∂ν t
  let F := fun t => ∫ x, |u t x - v t x| ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hUc : ContinuousOn U (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => |u t x|) (hu.abs)
  have hVc : ContinuousOn V (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => |v t x|) (hv.abs)
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => |u t x - v t x|) ((hu.sub hv).abs)
  have hp (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ U t + V t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hus : Continuous (u t) := continuousOn_univ.mp
      (hu.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    have hvs : Continuous (v t) := continuousOn_univ.mp
      (hv.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    have hui : Integrable (fun x => |u t x|) (ν t) :=
      hus.abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hvi : Integrable (fun x => |v t x|) (ν t) :=
      hvs.abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hfi : Integrable (fun x => |u t x - v t x|) (ν t) :=
      (hus.sub hvs).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hb := integral_mono hfi (hui.add hvi)
      (fun x => by
        simpa only [Pi.add_apply, sub_eq_add_neg, abs_neg] using abs_add_le (u t x) (-v t x))
    dsimp only [Pi.add_apply] at hb
    rw [integral_add hui hvi] at hb
    exact hb
  have hFi : IntervalIntegrable F volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hFc)
  have hUi : IntervalIntegrable U volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hUc)
  have hVi : IntervalIntegrable V volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hVc)
  have hb := intervalIntegral.integral_mono_on hsd hFi (hUi.add hVi) hp
  rw [intervalIntegral.integral_add hUi hVi] at hb
  exact ⟨hFc.integrableOn_Icc, hb⟩

/-- The second moment of a difference is controlled by the
corresponding moments of both observables. All time integrability is derived. -/
theorem sq_sub_time_integrable_and_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u v : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ)) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let F := fun t => ∫ x, (u t x - v t x) ^ 2 ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ 2 * (∫ t in s..d, ∫ x, u t x ^ 2 ∂ν t) +
        2 * (∫ t in s..d, ∫ x, v t x ^ 2 ∂ν t) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let U := fun t => ∫ x, u t x ^ 2 ∂ν t
  let V := fun t => ∫ x, v t x ^ 2 ∂ν t
  let F := fun t => ∫ x, (u t x - v t x) ^ 2 ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hUc : ContinuousOn U (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => u t x ^ 2) (hu.pow 2)
  have hVc : ContinuousOn V (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => v t x ^ 2) (hv.pow 2)
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => (u t x - v t x) ^ 2) ((hu.sub hv).pow 2)
  have hp (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ 2 * U t + 2 * V t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hus : Continuous (u t) := continuousOn_univ.mp
      (hu.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    have hvs : Continuous (v t) := continuousOn_univ.mp
      (hv.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
    have hui : Integrable (fun x => u t x ^ 2) (ν t) :=
      (hus.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hvi : Integrable (fun x => v t x ^ 2) (ν t) :=
      (hvs.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hfi : Integrable (fun x => (u t x - v t x) ^ 2) (ν t) :=
      ((hus.sub hvs).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hb := integral_mono hfi ((hui.const_mul 2).add (hvi.const_mul 2))
      (fun x => by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (u t x + v t x)])
    dsimp only [Pi.add_apply] at hb
    rw [integral_add (hui.const_mul 2) (hvi.const_mul 2), integral_const_mul,
      integral_const_mul] at hb
    exact hb
  have hFi : IntervalIntegrable F volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hFc)
  have hUi : IntervalIntegrable U volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hUc)
  have hVi : IntervalIntegrable V volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hVc)
  have hb := intervalIntegral.integral_mono_on hsd hFi
    ((hUi.const_mul 2).add (hVi.const_mul 2)) hp
  rw [intervalIntegral.integral_add (hUi.const_mul 2) (hVi.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hb
  exact ⟨hFc.integrableOn_Icc, hb⟩

end RicciFlow.Analysis.Heat.Evolving
