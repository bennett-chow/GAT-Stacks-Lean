/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedScalarTraceError
import RicciFlow.Bamler.Structure.ScalarTraceSolitonThreshold

/-! # The second and fourth weighted almost-soliton identities -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual second and fourth source integrands are the bracket error
minus one and two traces. Both normalized integrals have the same
explicit modulus, at arbitrary scale and base time. -/
theorem IsAlmostSelfsimilar.integral_exp_scalar_soliton_errors_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    let f := fun t => kernelPotential S.family.metric K t T p
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    (r⁻¹ ^ 2 * (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
      ∫ x, |(T - t) * (-normGradSqFun (S.family.metric t) (f t) x +
        laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) x) +
          f t x - (Module.finrank ℝ E : ℝ) / 2 - W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤
      weightedScalarTraceSolitonError (Module.finrank ℝ E) Y ε δ) ∧
    (r⁻¹ ^ 2 * (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
      ∫ x, |-(T - t) * (normGradSqFun (S.family.metric t) (f t) x +
        metricScalarAt (S.family.metric t) x) + f t x - W| * Real.exp (α * f t x)
          ∂conjugateKernelMeasure S.family.metric K T p t) ≤
      weightedScalarTraceSolitonError (Module.finrank ℝ E) Y ε δ) := by
  have htrace : 0 ≤ weightedTraceSolitonError (Module.finrank ℝ E) Y ε δ :=
    mul_nonneg (Real.sqrt_nonneg _) (weightedTraceSolitonConstant_pos _ _ _).le
  have hcommon (c : ℝ) (hc : |c| ≤ 2) :=
    ((h.weighted_scalar_trace_error_integrable_and_le hS hK hg ha hTb hflow hcarrier
      hε hsmall hα hanchor c).2).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc htrace))
  have h1 := hcommon 1 (by norm_num)
  have h2 := hcommon 2 (by norm_num)
  dsimp only [weightedScalarTraceSolitonError]
  constructor
  · convert h1 using 1
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    apply integral_congr_ae
    filter_upwards with x
    congr 2
    unfold perelmanDifferentialBracket kernelSolitonTrace
    ring
  · convert h2 using 1
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    apply integral_congr_ae
    filter_upwards with x
    congr 2
    unfold perelmanDifferentialBracket kernelSolitonTrace
    ring

/-- The exact epsilon conclusions of `eq_alm_ss_identity_2` and
`eq_alm_ss_identity_4`, using one explicit positive threshold. -/
theorem IsAlmostSelfsimilar.integral_exp_scalar_soliton_errors_le_of_le_threshold
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ weightedScalarTraceSolitonThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    let f := fun t => kernelPotential S.family.metric K t T p
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    (r⁻¹ ^ 2 * (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
      ∫ x, |(T - t) * (-normGradSqFun (S.family.metric t) (f t) x +
        laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) x) +
          f t x - (Module.finrank ℝ E : ℝ) / 2 - W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    (r⁻¹ ^ 2 * (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
      ∫ x, |-(T - t) * (normGradSqFun (S.family.metric t) (f t) x +
        metricScalarAt (S.family.metric t) x) + f t x - W| * Real.exp (α * f t x)
          ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) := by
  have hh := h.integral_exp_scalar_soliton_errors_le hS hK hg ha hTb hflow hcarrier
    hε (hsmall.trans (min_le_left _ _)) hα hanchor
  have hb := weightedScalarTraceSolitonError_le_of_le_threshold (Module.finrank ℝ E) Y hε.1 hsmall
  exact ⟨hh.1.trans hb, hh.2.trans hb⟩

end RicciFlow.Bamler.Structure
