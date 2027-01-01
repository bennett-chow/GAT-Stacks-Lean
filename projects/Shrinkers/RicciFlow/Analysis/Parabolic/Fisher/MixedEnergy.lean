/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Fisher.MixedTerm

/-! # Finite weighted L2 energy and decay of the mixed term -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- A genuine finite nonnegative energy bound supplies integrability and the
mixed estimate. The extended integral prevents totalized real integration from
silently accepting an infinite weighted energy. -/
theorem mixed_entropy_gradient_of_energy_bound
    (g : SmoothRiemannianMetric I M) (μ : Measure M) (n : ℕ) {τ C G : ℝ}
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hτ : 0 < τ) (hC : 0 ≤ C) (hG : 0 ≤ G) (h : M → ℝ)
    (hI : Integrable (fun x => g.inner x (gradientFun g u x) (gradientFun g u x) / u x) μ)
    (hIb : (∫ x, g.inner x (gradientFun g u x) (gradientFun g u x) / u x ∂μ) ≤ C / τ)
    (hHb : (∫⁻ x, ENNReal.ofReal (u x *
      g.inner x (gradientFun g h x) (gradientFun g h x)) ∂μ) ≤ ENNReal.ofReal (G ^ 2)) :
    Integrable (fun x => u x * g.inner x (gradientFun g (perelmanPotential n τ u) x)
      (gradientFun g h x)) μ ∧
    |2 * τ * (∫ x, u x * g.inner x (gradientFun g (perelmanPotential n τ u) x)
      (gradientFun g h x) ∂μ)| ≤ 2 * G * Real.sqrt C * Real.sqrt τ := by
  have hm : Measurable (fun x => u x * g.inner x
      (gradientFun g h x) (gradientFun g h x)) :=
    hu.continuous.measurable.mul (measurable_inner_gradientFun g h h)
  have hp : ∀ᵐ x ∂μ, 0 ≤ u x * g.inner x (gradientFun g h x) (gradientFun g h x) :=
    Eventually.of_forall fun x => mul_nonneg (hpos x).le (metric_inner_self_nonneg g x _)
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hp).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hHb)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at hHb
  have hb := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg G)).mp hHb
  exact ⟨(integrable_mixed_entropy_gradient g μ n hu hpos hτ h hI hi).1,
    mixed_entropy_gradient_coarse_bound g μ n hu hpos hτ hC hG h hI hi hIb hb⟩

/-- The square-root time bound implies decay without any regularity assumption
on the mixed pairing as a function of time. -/
theorem tendsto_zero_of_sqrt_time_bound {F : ℝ → ℝ} {L C : ℝ}
    (hbound : ∀ τ ∈ Ioc 0 L, |F τ| ≤ C * Real.sqrt τ) :
    Tendsto F (𝓝[Ioc 0 L] 0) (𝓝 0) := by
  apply squeeze_zero_norm' (by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    simpa only [Real.norm_eq_abs] using hbound τ hτ)
  have hs : Tendsto Real.sqrt (𝓝[Ioc 0 L] 0) (𝓝 (Real.sqrt (0 : ℝ))) :=
    Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [Real.sqrt_zero, mul_zero] using hs.const_mul C

end RicciFlow.Analysis.Parabolic
