/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Poincare
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity

/-! # Spacetime square bounds from conjugate Poincare

The nonzero-mean form is the one in MSM 293, Chapter-06.tex,
Thm_Poincare and eq_Poincare_no_average. The existing actual-kernel
Poincare theorem supplies the pointwise-in-time estimate here.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrating the actual-kernel Poincare inequality bounds a test's
spacetime second moment by its gradient energy and its conjugate means.
The super-Ricci inequality is needed up to the terminal pole, while the
test is required to be smooth only on its own closed band. -/
theorem integral_sq_le_of_gradient_energy_and_mean_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T A m : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hSR : ∀ q ∈ Ioo s T, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hmean : ∀ t ∈ Icc s d, |∫ x, u t x ∂conjugateKernelMeasure g K T p t| ≤ m)
    (henergy : (∫ t in s..d, ∫ x, normGradSqFun (g t) (u t) x
      ∂conjugateKernelMeasure g K T p t) ≤ A) :
    (∫ t in s..d, ∫ x, u t x ^ 2 ∂conjugateKernelMeasure g K T p t) ≤
      2 * (T - s) * A + (d - s) * m ^ 2 := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let F := fun t => ∫ x, u t x ^ 2 ∂ν t
  let G := fun t => ∫ x, normGradSqFun (g t) (u t) x ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _ (hu.continuousOn.pow 2)
  have hGc : ContinuousOn G (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _
      (gradient_norm_sq_continuousOn_family g hmetric u hu)
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ 2 * (T - s) * G t + m ^ 2 := by
    have htT : t < T := ht.2.trans_lt hdT
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) htT.le hTb p
    have hus : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
      contMDiffOn_univ.mp (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun _ _ => ⟨ht, mem_univ _⟩))
    have hp := (kernelEvolution_two_poincare hK hg (has.trans ht.1) htT hTb (u t) hus
      (fun q hq => hSR q ⟨ht.1.trans_lt hq.1, hq.2⟩) p).2
    have hi : MemLp (u t) 2 (ν t) :=
      hus.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [ProbabilityTheory.variance_eq_sub hi] at hp
    change F t - (∫ x, u t x ∂ν t) ^ 2 ≤ 2 * (T - t) * G t at hp
    have hm : (∫ x, u t x ∂ν t) ^ 2 ≤ m ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hmean t ht) 2
    have hG₀ : 0 ≤ G t := integral_nonneg (fun x => normGradSqFun_nonneg (g t) (u t) x)
    have hc := mul_le_mul_of_nonneg_right
      (show 2 * (T - t) ≤ 2 * (T - s) by linarith only [ht.1]) hG₀
    linarith only [hp, hm, hc]
  have hFi := hFc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hGi := hGc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hb := intervalIntegral.integral_mono_on hsd hFi
    ((hGi.const_mul (2 * (T - s))).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add (hGi.const_mul (2 * (T - s))) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hb
  have hc : 0 ≤ 2 * (T - s) := mul_nonneg (by norm_num) (sub_nonneg.mpr (hsd.trans hdT.le))
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left henergy hc) le_rfl)

end RicciFlow.Analysis.Heat.Evolving
