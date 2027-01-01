/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientNormSubsolution
import RicciFlow.Analysis.Heat.Evolving.Hypercontractivity

/-! # Hypercontractivity of the actual heat-gradient length

The regularized length is a smooth subsolution. Uniform approximation and
Minkowski remove the regularization, including at critical points. Only the
original closed solution band is used, strictly before the kernel pole.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual gradient length satisfies the sharp same-kernel
hypercontractive estimate. The gradient may vanish; the heat solution
need only exist on its original closed band, strictly before the pole.
The super-Ricci metric condition is required up to the pole. -/
theorem heat_gradient_hypercontractivity
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTb : T ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hheat : ∀ r ∈ Ioo s d, ∀ y,
      HasDerivAt (fun t => u t y) (sliceLaplacian g r (u r) y) r)
    (hSR : ∀ r ∈ Ioo s T, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun t => (g t).inner y V V) r)
    {p q : ℝ} (hq : 1 < q) (hqp : q ≤ p)
    (hpq : (p - 1) / (q - 1) ≤ (T - s) / (T - d)) (x : M) :
    lpNorm (fun y => Real.sqrt (normGradSqFun (g d) (u d) y)) (ENNReal.ofReal p)
        (conjugateKernelMeasure g K T x d) ≤
      lpNorm (fun y => Real.sqrt (normGradSqFun (g s) (u s) y)) (ENNReal.ofReal q)
        (conjugateKernelMeasure g K T x s) := by
  let ν := fun t => conjugateKernelMeasure g K T x t
  let Q := fun t y => normGradSqFun (g t) (u t) y
  let v := fun t y => Real.sqrt (Q t y)
  have hmetric := hg.contMDiffOn.mono (prod_mono
    (Icc_subset_Icc has (hdT.le.trans hTb)) Subset.rfl)
  have hQ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
      g hmetric hu
  have hv : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ) := hQ.continuousOn.sqrt
  have hvs : Continuous (v s) := continuousOn_univ.mp
    (hv.uncurry_left s (show s ∈ Icc s d from ⟨le_rfl, hsd.le⟩))
  let := hK.isProbabilityMeasure_conjugate has (hsd.trans hdT).le hTb x
  let := hK.isProbabilityMeasure_conjugate (has.trans hsd.le) hdT.le hTb x
  have hvmem := hvs.memLp_of_hasCompactSupport (μ := ν s)
    (p := ENNReal.ofReal q) (HasCompactSupport.of_compactSpace _)
  change lpNorm (v d) (ENNReal.ofReal p) (ν d) ≤ lpNorm (v s) (ENNReal.ofReal q) (ν s)
  apply le_of_forall_pos_le_add
  intro ε hε
  let w := fun t y => Real.sqrt (Q t y + ε ^ 2)
  have hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Icc s d ×ˢ univ) :=
    sqrt_gradient_energy_contMDiffOn_family g hmetric hu (sq_pos_of_pos hε)
  have hws (r : ℝ) (hr : r ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (w r) :=
    contMDiffOn_univ.mp (hw.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨hr, mem_univ y⟩))
  have hwd (r : ℝ) (hr : r ∈ Ioo s d) (y : M) :
      DifferentiableAt ℝ (fun t => w t y) r :=
    ((hw.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun t ht => ⟨ht, mem_univ y⟩)).contDiffOn.contDiffAt
        (Icc_mem_nhds hr.1 hr.2)).differentiableAt (by simp)
  have hsub (r : ℝ) (hr : r ∈ Ioo s d) (y : M) :
      deriv (fun t => w t y) r ≤ sliceLaplacian g r (w r) y :=
    heat_sqrt_gradient_energy_subsolution_of_superRicci hg has (hdT.le.trans hTb) u
      (hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) hr (sq_pos_of_pos hε)
      (hheat r hr) (hSR r ⟨hr.1, hr.2.trans hdT⟩) y
  have hfirst : lpNorm (v d) (ENNReal.ofReal p) (ν d) ≤
      lpNorm (w d) (ENNReal.ofReal p) (ν d) := by
    apply lpNorm_mono_real ((hws d ⟨hsd.le, le_rfl⟩).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hsecond := conjugateKernel_hypercontractivity hK hg has hsd hdT hTb w
    hw.continuousOn (fun r hr => (hws r (Ioo_subset_Icc_self hr)).of_le (by simp))
    hwd (Or.inr ⟨fun _ _ _ => Real.sqrt_nonneg _, hsub⟩) hSR hq hqp hpq x
  have hthird : lpNorm (w s) (ENNReal.ofReal q) (ν s) ≤
      lpNorm (fun y => v s y + ε) (ENNReal.ofReal q) (ν s) := by
    apply lpNorm_mono_real ((hvs.add continuous_const).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (Real.sqrt_nonneg _) hε.le, ?_⟩
    have hsq := Real.sq_sqrt (normGradSqFun_nonneg (g s) (u s) y)
    have hcross := mul_nonneg (Real.sqrt_nonneg (Q s y)) hε.le
    dsimp only [v, Q, Pi.add_apply] at hcross ⊢
    nlinarith only [hsq, hcross]
  have htri := lpNorm_add_le (g := fun _ => ε) hvmem (ENNReal.one_le_ofReal.mpr hq.le)
  have hlast : lpNorm (fun y => v s y + ε) (ENNReal.ofReal q) (ν s) ≤
      lpNorm (v s) (ENNReal.ofReal q) (ν s) + ε := by
    simpa only [Pi.add_def,
      lpNorm_const' (show ENNReal.ofReal q ≠ 0 by positivity) ENNReal.ofReal_ne_top,
      Measure.real, measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one,
      Real.norm_eq_abs, abs_of_pos hε] using htri
  exact ((hfirst.trans hsecond).trans hthird).trans hlast

end RicciFlow.Analysis.Heat.Evolving
