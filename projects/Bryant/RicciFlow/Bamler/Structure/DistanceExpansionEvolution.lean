/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DistanceExpansionRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelExpectationLocal

/-! # Evolution of the heat test under a second conjugate kernel -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact expectation derivative uses a test from the first pole and
the conjugate measure of the second pole, with no ordering of terminal times. -/
theorem integral_selfsimilarHeatTest_hasDerivAt
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s t T₀ T₁ : ℝ} (hflow : Ioo a T₀ ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hat : a < t) (hst : s < t) (ht₀ : t < T₀) (h₀b : T₀ ≤ b)
    (ht₁ : t < T₁) (h₁b : T₁ ≤ b) (p q : M) (W : ℝ) :
    let f := kernelPotential S.base.metric K t T₀ p
    let τ := T₀ - t
    HasDerivAt
      (fun r => ∫ x, selfsimilarHeatTest S.base.metric K T₀ s p W r x
        ∂conjugateKernelMeasure S.base.metric K T₁ q r)
      (∫ x, ((perelmanDifferentialBracket (S.base.metric t) τ f x - W) / (t - s) +
          τ * (-τ * (normGradSqFun (S.base.metric t) f x + metricScalarAt (S.base.metric t) x) +
            f x - W) / (t - s) ^ 2 + τ ^ 2 * metricScalarAt (S.base.metric t) x / (t - s) ^ 2) *
        selfsimilarHeatTest S.base.metric K T₀ s p W t x
        ∂conjugateKernelMeasure S.base.metric K T₁ q t) t := by
  let V := Ioo (max a s) (min T₀ T₁)
  have hV₀ : V ⊆ Ico a T₀ := fun r hr =>
    ⟨(lt_of_le_of_lt (le_max_left a s) hr.1).le,
      lt_of_lt_of_le hr.2 (min_le_left T₀ T₁)⟩
  have hV₁ : V ⊆ Ioo a T₁ := fun r hr =>
    ⟨lt_of_le_of_lt (le_max_left a s) hr.1,
      lt_of_lt_of_le hr.2 (min_le_right T₀ T₁)⟩
  have hsV : ∀ r ∈ V, s < r := fun r hr => lt_of_le_of_lt (le_max_right a s) hr.1
  have htV : t ∈ V := ⟨max_lt hat hst, lt_min ht₀ ht₁⟩
  have hh := conjugateKernelMeasure_integral_hasDerivAt_on hg hK isOpen_Ioo hV₁ htV h₁b q
    (selfsimilarHeatTest_contMDiffOn hK h₀b p W hV₀ hsV)
  apply hh.congr_deriv
  apply integral_congr_ae
  filter_upwards with x
  exact selfsimilarHeatTest_heat_eq S hS hflow hg hK ⟨hat, ht₀⟩ h₀b hst p x W

end RicciFlow.Bamler.Structure
