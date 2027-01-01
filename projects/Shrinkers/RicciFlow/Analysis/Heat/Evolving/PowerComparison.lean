/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Analysis.Inequalities.PowerThreshold

/-! # Real powers under moving kernel energy integrals -/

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

/-- Compare a real-power weighted energy to the mass and a higher natural
moment at any positive scale. All integrability follows from original-band
joint continuity; zero exponents and coincident band endpoints are included. -/
theorem rpow_energy_time_integrable_and_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (F w : ℝ → M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ))
    (hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ))
    (hF0 : ∀ t ∈ Icc s d, ∀ x, 0 ≤ F t x)
    (hw0 : ∀ t ∈ Icc s d, ∀ x, 0 ≤ w t x)
    {r q : ℝ} {m : ℕ} (hr : 0 < r) (hq : 0 ≤ q) (hqm : q ≤ m) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    IntegrableOn (fun t => ∫ x, F t x * w t x ^ q ∂ν t) (Icc s d) ∧
      (∫ t in s..d, ∫ x, F t x * w t x ^ q ∂ν t) ≤
        r ^ q * ((∫ t in s..d, ∫ x, F t x ∂ν t) +
          (∫ t in s..d, ∫ x, F t x * w t x ^ m ∂ν t) / r ^ m) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hc {v : ℝ → M → ℝ} (hv : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, v t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT))
      hTb p htime v hv
  have hqc : ContinuousOn (Function.uncurry (fun t x => F t x * w t x ^ q))
      (Icc s d ×ˢ univ) := hF.mul (hw.rpow_const (fun _ _ => Or.inr hq))
  have hmc : ContinuousOn (Function.uncurry (fun t x => F t x * w t x ^ m))
      (Icc s d ×ˢ univ) := hF.mul (hw.pow m)
  have hFc := hc hF
  have hQc := hc hqc
  have hMc := hc hmc
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, F t x * w t x ^ q ∂ν t) ≤
      r ^ q * ((∫ x, F t x ∂ν t) + (∫ x, F t x * w t x ^ m ∂ν t) / r ^ m) := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hi {v : ℝ → M → ℝ} (hv : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ)) :
        Integrable (v t) (ν t) :=
      (continuousOn_univ.mp (hv.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ _ => ⟨ht, mem_univ _⟩))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ∫ x, r ^ q * (F t x + (F t x * w t x ^ m) / r ^ m) ∂ν t := by
        apply integral_mono (hi hqc) (((hi hF).add ((hi hmc).div_const _)).const_mul _)
        intro x
        change F t x * w t x ^ q ≤ r ^ q * (F t x + (F t x * w t x ^ m) / r ^ m)
        have hh := mul_le_mul_of_nonneg_left
          (Real.rpow_le_scale_mul_one_add_pow_div (hw0 t ht x) hr hq hqm) (hF0 t ht x)
        convert hh using 1
        rw [div_pow]
        ring
      _ = _ := by
        rw [integral_const_mul, integral_add (hi hF) ((hi hmc).div_const _), integral_div]
  refine ⟨hQc.integrableOn_Icc, ?_⟩
  have hiF := hFc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hiM := hMc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hb := intervalIntegral.integral_mono_on hsd
    (hQc.intervalIntegrable_of_Icc (μ := volume) hsd)
    ((hiF.add (hiM.div_const _)).const_mul _) hpoint
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hiF (hiM.div_const _), intervalIntegral.integral_div] at hb
  exact hb

end RicciFlow.Analysis.Heat.Evolving
