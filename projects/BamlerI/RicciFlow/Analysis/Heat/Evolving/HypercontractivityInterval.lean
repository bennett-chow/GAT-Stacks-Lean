/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Hypercontractivity
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Geometry.Flow.RicciFlow.Interval

/-!
# Hypercontractivity on the original Ricci-flow time domain

Bamler I, arXiv:2008.07093v3, Section 12, equation `eq_hyp_cont_ineq`.
The actual Ricci equation supplies the metric evolution inequality. The same
original kernel defines both conjugate measures, and only the admitted closed
past window is used. Signed solutions and nonnegative subsolutions share the
finite spatial-C2 and interior-time differentiability interface.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The printed finite-exponent integral inequality on the original time set.
The sharp ratio allows equality, as does q ≤ p. No future extension beyond
the terminal pole is required. -/
theorem conjugateKernel_hypercontractivity_backwards_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {t₀ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂)
    (hwindow : Icc (t₀ - τ₂) t₀ ⊆ J)
    (u : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc (t₀ - τ₂) (t₀ - τ₁) ×ˢ univ))
    (hu2 : ∀ z ∈ Ioo (t₀ - τ₂) (t₀ - τ₁), ContMDiff I 𝓘(ℝ, ℝ) 2 (u z))
    (hud : ∀ z ∈ Ioo (t₀ - τ₂) (t₀ - τ₁), ∀ y,
      DifferentiableAt ℝ (fun w => u w y) z)
    (hcase : (∀ z ∈ Ioo (t₀ - τ₂) (t₀ - τ₁), ∀ y,
        deriv (fun w => u w y) z = sliceLaplacian g z (u z) y) ∨
      ((∀ z ∈ Icc (t₀ - τ₂) (t₀ - τ₁), ∀ y, 0 ≤ u z y) ∧
        (∀ z ∈ Ioo (t₀ - τ₂) (t₀ - τ₁), ∀ y,
          deriv (fun w => u w y) z ≤ sliceLaplacian g z (u z) y)))
    {p q : ℝ} (hq : 1 < q) (hqp : q ≤ p)
    (hpq : (p - 1) / (q - 1) ≤ τ₂ / τ₁) (x : M) :
    (∫ y, |u (t₀ - τ₁) y| ^ p ∂conjugateKernelMeasure g K t₀ x (t₀ - τ₁)) ^
        (1 / p) ≤
      (∫ y, |u (t₀ - τ₂) y| ^ q ∂conjugateKernelMeasure g K t₀ x (t₀ - τ₂)) ^
        (1 / q) := by
  have hgap : t₀ - τ₂ < t₀ := by linarith
  have hk : IsEvolvingHeatKernel g (t₀ - τ₂) t₀ K := hK _ _ hgap hwindow
  have hg : MetricFamilyLocallySmoothOn g (t₀ - τ₂) t₀ :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  have hSR : ∀ z ∈ Ioo (t₀ - τ₂) t₀, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g z) y V V ≤ deriv (fun w => (g w).inner y V V) z := by
    intro z hz y V
    have hd := (hflow.equation z (hwindow ⟨hz.1.le, hz.2.le⟩) y V V).mono hwindow
    exact le_of_eq (hd.hasDerivAt (Icc_mem_nhds hz.1 hz.2)).deriv.symm
  have hbound := conjugateKernel_hypercontractivity_backwards hk hg
    hτ₁ hτ₂ le_rfl le_rfl u hu hu2 hud hcase hSR hq hqp hpq x
  have hfirst : Continuous (u (t₀ - τ₁)) := hu.comp_continuous
    (continuous_const.prodMk continuous_id)
    (fun y => ⟨⟨by linarith, le_rfl⟩, mem_univ y⟩)
  have hsecond : Continuous (u (t₀ - τ₂)) := hu.comp_continuous
    (continuous_const.prodMk continuous_id)
    (fun y => ⟨⟨le_rfl, by linarith⟩, mem_univ y⟩)
  have hp : 0 < p := (zero_lt_one.trans hq).trans_le hqp
  have hqpos : 0 < q := zero_lt_one.trans hq
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
      hfirst.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
      hsecond.aestronglyMeasurable] at hbound
  simpa only [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hqpos.le,
    Real.norm_eq_abs, one_div] using hbound

end RicciFlow.Analysis.Heat.Evolving
