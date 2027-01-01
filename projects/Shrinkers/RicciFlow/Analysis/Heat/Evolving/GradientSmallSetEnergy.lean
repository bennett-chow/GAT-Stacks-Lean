/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientHypercontractivity
import RicciFlow.MeasureTheory.Function.LpNormRestriction

/-! # Small-set control of actual heat-gradient energy

Hypercontractivity turns an earlier energy bound into quantitative control
of gradient energy on every small kernel-mass set at a later time. This is
the tail estimate needed to prevent loss of residual energy in cylinder limits.
No a priori uniform gradient bound on the heat solution is assumed.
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

/-- Later gradient energy on a set is bounded by the earlier total energy
times a positive power of its kernel mass when `p > 2`. The endpoint `p=2`
also holds, but gives no small-set gain. -/
theorem heat_gradient_energy_restrict_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTb : T ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hheat : ∀ r ∈ Ioo s d, ∀ y,
      HasDerivAt (fun t => u t y) (sliceLaplacian g r (u r) y) r)
    (hSR : ∀ r ∈ Ioo s T, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun t => (g t).inner y V V) r)
    {p : ℝ} (hp : 2 ≤ p) (hpq : p - 1 ≤ (T - s) / (T - d)) (x : M) (A : Set M) :
    (∫ y in A, normGradSqFun (g d) (u d) y ∂conjugateKernelMeasure g K T x d) ≤
      (∫ y, normGradSqFun (g s) (u s) y ∂conjugateKernelMeasure g K T x s) *
        ((conjugateKernelMeasure g K T x d).real A) ^ (1 - 2 / p) := by
  let ν := fun t => conjugateKernelMeasure g K T x t
  let Q := fun t y => normGradSqFun (g t) (u t) y
  let v := fun t y => Real.sqrt (Q t y)
  let := hK.isProbabilityMeasure_conjugate has (hsd.trans hdT).le hTb x
  let := hK.isProbabilityMeasure_conjugate (has.trans hsd.le) hdT.le hTb x
  have hmetric := hg.contMDiffOn.mono (prod_mono
    (Icc_subset_Icc has (hdT.le.trans hTb)) Subset.rfl)
  have hQ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
      g hmetric hu
  have hv : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ) := hQ.continuousOn.sqrt
  have hvs_cont : Continuous (v s) :=
    continuousOn_univ.mp (hv.uncurry_left s (show s ∈ Icc s d from ⟨le_rfl, hsd.le⟩))
  have hvd_cont : Continuous (v d) :=
    continuousOn_univ.mp (hv.uncurry_left d (show d ∈ Icc s d from ⟨hsd.le, le_rfl⟩))
  have hvs : MemLp (v s) 2 (ν s) :=
    hvs_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvd : MemLp (v d) (ENNReal.ofReal p) (ν d) :=
    hvd_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := heat_gradient_hypercontractivity hK hg has hsd hdT hTb u hu hheat hSR
    (q := 2) (p := p) (by norm_num) hp (by norm_num; linarith) x
  norm_num only [ENNReal.ofReal_ofNat] at hh
  have ht := setIntegral_norm_sq_le_lpNorm_sq_mul_rpow_measure hp hvd A (measure_ne_top _ _)
  have he (r : ℝ) : (fun y => ‖v r y‖ ^ 2) = Q r := by
    funext y
    simp only [v, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (normGradSqFun_nonneg (g r) (u r) y)
  have hs : lpNorm (v s) 2 (ν s) ^ 2 = ∫ y, Q s y ∂ν s := by
    rw [lpNorm_two_sq_eq_integral_norm_sq hvs, he s]
  have hsq := (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mpr hh
  have hmul := mul_le_mul_of_nonneg_right hsq
    (Real.rpow_nonneg (measureReal_nonneg (μ := ν d) (s := A)) (1 - 2 / p))
  rw [hs] at hmul
  rw [he d] at ht
  exact ht.trans hmul

end RicciFlow.Analysis.Heat.Evolving
