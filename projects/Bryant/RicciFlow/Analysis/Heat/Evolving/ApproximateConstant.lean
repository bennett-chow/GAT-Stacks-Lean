/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # A single constant from mean fluctuation and an approximate mean

This is the final analytic reduction in Bamler III
`Lem_nabu_almost_constant`. The geometric application must still produce
the spatial fluctuation, approximate-mean error, and temporal oscillation.
-/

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

/-- A continuous approximate twice-mean with bounded oscillation determines
one explicit constant controlling the weighted space-time fluctuation.
All integrability is derived; all budgets remain integrated in time. -/
theorem fluctuation_from_approximate_mean_integrable_and_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T A B V : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (q : ℝ → M → ℝ) (Z : ℝ → ℝ)
    (hq : ContinuousOn (Function.uncurry q) (Icc s d ×ˢ univ))
    (hZ : ContinuousOn Z (Icc s d))
    (hA : (∫ t in s..d, ∫ x, |q t x - ∫ y, q t y ∂conjugateKernelMeasure g K T p t|
      ∂conjugateKernelMeasure g K T p t) ≤ A)
    (hB : (∫ t in s..d, |2 * (∫ x, q t x ∂conjugateKernelMeasure g K T p t) - Z t|) ≤ B)
    (hV : ∀ t ∈ Icc s d, |Z t - Z s| ≤ V) :
    let F := fun t => (T - t)⁻¹ * ∫ x, |q t x - Z s / 2|
      ∂conjugateKernelMeasure g K T p t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ (T - d)⁻¹ * (A + B / 2 + (d - s) * V / 2) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let Q := fun t => ∫ x, q t x ∂ν t
  let P := fun t => ∫ x, |q t x - Z s / 2| ∂ν t
  let D := fun t => ∫ x, |q t x - Q t| ∂ν t
  let C := fun t => |2 * Q t - Z t|
  let F := fun t => (T - t)⁻¹ * P t
  let G := fun t => D t + C t / 2 + V / 2
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hQc : ContinuousOn Q (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime q hq
  have hdc : ContinuousOn (fun z : ℝ × M => |q z.1 z.2 - Q z.1|) (Icc s d ×ˢ univ) :=
    (hq.sub (hQc.comp continuousOn_fst (fun z hz => hz.1))).abs
  have hDc : ContinuousOn D (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => |q t x - Q t|) hdc
  have hPc : ContinuousOn P (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => |q t x - Z s / 2|) (hq.sub continuousOn_const).abs
  have hCc : ContinuousOn C (Icc s d) := ((continuousOn_const.mul hQc).sub hZ).abs
  have hFc : ContinuousOn F (Icc s d) :=
    ((continuousOn_const.sub continuousOn_id).inv₀
      (fun t ht => ne_of_gt (sub_pos.mpr (ht.2.trans_lt hdT)))).mul hPc
  have hGc : ContinuousOn G (Icc s d) := (hDc.add (hCc.div_const 2)).add continuousOn_const
  have hp (t : ℝ) (ht : t ∈ Icc s d) : P t ≤ G t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hqs : Continuous (q t) := continuousOn_univ.mp (hq.uncurry_left t ht)
    have hpi : Integrable (fun x => |q t x - Z s / 2|) (ν t) :=
      (hqs.sub continuous_const).abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hdi : Integrable (fun x => |q t x - Q t|) (ν t) :=
      (hqs.sub continuous_const).abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpoint (x : M) : |q t x - Z s / 2| ≤ |q t x - Q t| + C t / 2 + V / 2 := by
      have he : q t x - Z s / 2 =
          (q t x - Q t) + (2 * Q t - Z t) / 2 + (Z t - Z s) / 2 := by ring
      rw [he]
      have hh := (abs_add_le ((q t x - Q t) + (2 * Q t - Z t) / 2)
        ((Z t - Z s) / 2)).trans
        (add_le_add_left (abs_add_le (q t x - Q t) ((2 * Q t - Z t) / 2)) _)
      simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
      dsimp only [C]
      linarith only [hh, hV t ht]
    have hh := integral_mono hpi ((hdi.add (integrable_const (C t / 2))).add
      (integrable_const (V / 2))) hpoint
    have hsum : Integrable (fun x => |q t x - Q t| + C t / 2) (ν t) :=
      hdi.add (integrable_const _)
    have heq₁ := integral_add hsum (integrable_const (V / 2))
    have heq₂ := integral_add hdi (integrable_const (C t / 2))
    dsimp only [Pi.add_apply] at hh heq₁ heq₂
    rw [heq₁, heq₂] at hh
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hh
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ (T - d)⁻¹ * G t := by
    exact (mul_le_mul_of_nonneg_right
      (inv_anti₀ (sub_pos.mpr hdT) (sub_le_sub_left ht.2 T))
      (integral_nonneg (fun x => abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (hp t ht) (inv_nonneg.mpr (sub_nonneg.mpr hdT.le)))
  have hFi : IntervalIntegrable F volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hFc)
  have hDi : IntervalIntegrable D volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hDc)
  have hCi : IntervalIntegrable C volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hCc)
  have hGi : IntervalIntegrable G volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hGc)
  have hG : (∫ t in s..d, G t) ≤ A + B / 2 + (d - s) * V / 2 := by
    change (∫ t in s..d, D t + C t / 2 + V / 2) ≤ _
    rw [intervalIntegral.integral_add (hDi.add (hCi.div_const 2)) intervalIntegrable_const,
      intervalIntegral.integral_add hDi (hCi.div_const 2), intervalIntegral.integral_div,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    have hh : (∫ t in s..d, D t) + (∫ t in s..d, C t) / 2 ≤ A + B / 2 :=
      add_le_add hA (div_le_div_of_nonneg_right hB (by norm_num : (0 : ℝ) ≤ 2))
    linarith only [hh]
  have hh := intervalIntegral.integral_mono_on hsd hFi (hGi.const_mul _) hpoint
  rw [intervalIntegral.integral_const_mul] at hh
  exact ⟨hFc.integrableOn_Icc, hh.trans (mul_le_mul_of_nonneg_left hG
    (inv_nonneg.mpr (sub_nonneg.mpr hdT.le)))⟩

end RicciFlow.Analysis.Heat.Evolving
