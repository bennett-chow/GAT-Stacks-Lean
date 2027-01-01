/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Quantitative increments of moving heat expectations

The moving-expectation derivative is integrated quantitatively by the mean
value theorem. Only continuity is required at the time endpoints; derivatives
and residual bounds are used strictly inside the prescribed interval.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Topology Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A uniform bound for the actual parabolic residual controls the change
of its moving heat expectation through both closed time endpoints. -/
theorem kernelEvolution_moving_increment_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo s t ×ˢ univ))
    (huc : ContinuousOn (Function.uncurry u) (Icc s t ×ˢ univ))
    (hres : ∀ r ∈ Ioo s t, ∀ y : M,
      ‖deriv (fun q => u q y) r - sliceLaplacian g r (u r) y‖ ≤ C)
    (x : M) :
    ‖kernelEvolution g K s (u s) t x - u t x‖ ≤ C * (t - s) := by
  rcases hst.eq_or_lt with he | hst
  · subst t
    simp only [kernelEvolution_self, sub_self, norm_zero, mul_zero, le_refl]
  let F : ℝ → ℝ := fun r => kernelEvolution g K r (u r) t x
  let D : ℝ → ℝ := fun r => kernelEvolution g K r
    (fun y => deriv (fun q => u q y) r - sliceLaplacian g r (u r) y) t x
  have hc : ContinuousOn F (Icc s t) := by
    have hc := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
      (Icc_subset_Icc has le_rfl) u huc
    apply hc.congr
    intro r hr
    exact hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb x (u r)
  have hd : ∀ r ∈ Ioo s t, HasDerivAt F (D r) r := fun r hr =>
    kernelEvolution_moving_hasDerivAt hK hg has htb hr u hu x
  have hb : ∀ r ∈ Ioo s t, ‖D r‖ ≤ C := by
    intro r hr
    let : IsProbabilityMeasure (conjugateKernelMeasure g K t x r) :=
      hK.isProbabilityMeasure_conjugate (has.trans hr.1.le) hr.2.le htb x
    dsimp only [D]
    rw [hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb x]
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := conjugateKernelMeasure g K t x r)
        (Eventually.of_forall (hres r hr))
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope F D hst hc hd
  have hh := hb r hr
  rw [he, norm_div, Real.norm_of_nonneg (sub_nonneg.mpr hst.le)] at hh
  have hh' := (div_le_iff₀ (sub_pos.mpr hst)).mp hh
  simpa only [F, kernelEvolution_self, norm_sub_rev] using hh'
end RicciFlow.Analysis.Heat.Evolving
