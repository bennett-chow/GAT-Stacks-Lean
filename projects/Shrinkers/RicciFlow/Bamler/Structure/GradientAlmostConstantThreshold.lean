/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.GradientAlmostConstant
import RicciFlow.Geometry.Operator.Gradient.ZeroDimension
import RicciFlow.Bamler.Structure.SplittingBandDegenerate

/-! # A uniform gradient-almost-constant threshold for every positive tolerance -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- A positive smallness threshold determined entirely by the scalar
parameters and dimension, before any flow, radius or test function. -/
def gradientAlmostConstantThreshold (n : ℕ) (Y A : ℝ) {ε δstar : ℝ}
    (hε : 0 < ε) (hδstar : 0 < δstar) : ℝ :=
  (exists_gradientAlmostConstant_threshold n Y A hε hδstar).choose

/-- The selected threshold is positive, fits the analytic band and
bounds the total error at every positive parameter below it. -/
theorem gradientAlmostConstantThreshold_spec (n : ℕ) (Y A : ℝ) {ε δstar : ℝ}
    (hε : 0 < ε) (hδstar : 0 < δstar) :
    0 < gradientAlmostConstantThreshold n Y A hε hδstar ∧
      gradientAlmostConstantThreshold n Y A hε hδstar ≤ ε / 2 ∧
      ∀ δ ∈ Ioc (0 : ℝ) (gradientAlmostConstantThreshold n Y A hε hδstar),
        gradientAlmostConstantBound n Y ε A δ ≤ δstar :=
  (exists_gradientAlmostConstant_threshold n Y A hε hδstar).choose_spec

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The gradient-almost-constant conclusion for every positive target
band tolerance and every dimension, from the two original combined budgets.
The scalar threshold is fixed before all geometric data. Connectedness
and the current physical-slab regularity assumptions remain explicit. -/
theorem IsAlmostSelfsimilar.gradient_almost_constant_of_le_threshold
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r s d Y A δstar : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : 0 < ε) (hδstar : 0 < δstar)
    (hsmall : δ ≤ gradientAlmostConstantThreshold (Module.finrank ℝ E) Y A hε hδstar)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hδ : (∫ t in s..d, ∫ x,
      (Real.sqrt (T - t))⁻¹ * |deriv (fun r => u r x) t| +
      normSq0S (S.family.metric t) x 2 (hessTensorAt (S.family.metric t) (u t) x)
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ δ)
    (hA : (∫ t in s..d, ∫ x,
      (T - t)⁻¹ ^ 5 * u t x ^ 8 +
      (T - t)⁻¹ * (normGradSqFun (S.family.metric t) (u t) x) ^ 2 +
      deriv (fun r => u r x) t ^ 2
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    ∃ q₀ : ℝ,
      IntegrableOn (fun t => ∫ x, (T - t)⁻¹ *
        |normGradSqFun (S.family.metric t) (u t) x - q₀|
        ∂conjugateKernelMeasure S.family.metric K T p t) (Icc s d) ∧
      (∫ t in s..d, ∫ x, (T - t)⁻¹ *
        |normGradSqFun (S.family.metric t) (u t) x - q₀|
        ∂conjugateKernelMeasure S.family.metric K T p t) ≤
        δstar := by
  by_cases hn : Module.finrank ℝ E = 0
  · refine ⟨0, ?_, ?_⟩
    · simpa only [normGradSqFun_eq_zero_of_finrank_eq_zero hn, sub_zero, abs_zero,
        mul_zero, integral_zero] using
        (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Icc s d))
    · simpa only [normGradSqFun_eq_zero_of_finrank_eq_zero hn, sub_zero, abs_zero,
        mul_zero, integral_zero, intervalIntegral.integral_zero] using hδstar.le
  by_cases hε1 : ε < 1
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    have hthreshold := gradientAlmostConstantThreshold_spec (Module.finrank ℝ E) Y A hε hδstar
    obtain ⟨q₀, hi, hb⟩ := h.gradient_almost_constant_integrable_and_le hS hK hg ha hTb
      hflow hcarrier ⟨hε, hε1⟩ (hsmall.trans hthreshold.2.1) hanchor hsd hband u hu hδ hA
    exact ⟨q₀, hi, hb.trans (hthreshold.2.2 δ ⟨h.epsilon_pos, hsmall⟩)⟩
  · have heq := eq_of_Icc_subset_splitting_band_of_one_le (le_of_not_gt hε1) hsd hband
    subst d
    refine ⟨0, ?_, ?_⟩
    · simp only [Icc_self]
      exact integrableOn_singleton
        (hx := by rw [Real.volume_singleton]; exact ENNReal.zero_lt_top)
    · simpa only [intervalIntegral.integral_same] using hδstar.le

end RicciFlow.Bamler.Structure
