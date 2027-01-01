/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.IntervalAlmostScalarMonotonicity

/-! # Scalar expectation almost monotonicity in every dimension

In rank zero the original scalar integrand is identically zero and integrable.
Positive dimension retains the original interval theorem and its threshold.
-/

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
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private theorem scalarExpectation_zero (hn : Module.finrank ℝ E = 0)
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (T : ℝ) (p : M) (t : ℝ) :
    Integrable (fun x => (T - t) * metricScalarAt (g t) x)
      (conjugateKernelMeasure g K T p t) ∧
    (∫ x, (T - t) * metricScalarAt (g t) x ∂conjugateKernelMeasure g K T p t) = 0 := by
  have hz : (fun x => (T - t) * metricScalarAt (g t) x) = (0 : M → ℝ) := by
    funext x
    rw [metricScalarAt_eq_zero_of_finrank_eq_zero (g t) hn, mul_zero]
    rfl
  constructor
  · rw [hz]
    exact integrable_zero M ℝ _
  · simp only [metricScalarAt_eq_zero_of_finrank_eq_zero (g t) hn, mul_zero, integral_zero]

/-- The original one-sided scalar expectation comparison for every positive
 target tolerance, including zero-dimensional model spaces. -/
theorem IsAlmostSelfsimilar.integral_tau_scalar_le_add_epsilon_on_interval_all_dimensions
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T δ ε r Y t₁ t₂ : ℝ} {p : M} (h : IsAlmostSelfsimilar S K T δ r p)
    (hε : 0 < ε)
    (hsmall : δ ≤ scalarAlmostMonotonicityThreshold (Module.finrank ℝ E) Y ε)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (ht₁ : t₁ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (ht₂ : t₂ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (horder : t₁ ≤ t₂) :
    (∫ x, (T - t₁) * metricScalarAt (S.family.metric t₁) x
      ∂conjugateKernelMeasure S.family.metric K T p t₁) ≤
    (∫ x, (T - t₂) * metricScalarAt (S.family.metric t₂) x
      ∂conjugateKernelMeasure S.family.metric K T p t₂) + ε := by
  by_cases hn : Module.finrank ℝ E = 0
  · rw [(scalarExpectation_zero hn S.family.metric K T p t₁).2,
      (scalarExpectation_zero hn S.family.metric K T p t₂).2, zero_add]
    exact hε.le
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact h.integral_tau_scalar_le_add_epsilon_on_interval hinterval hregular hflow hK
      hε hsmall hanchor ht₁ ht₂ horder

end RicciFlow.Bamler.Structure
