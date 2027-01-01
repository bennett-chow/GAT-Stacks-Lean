/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Variance.KernelBound
import RicciFlow.Analysis.Heat.Evolving.KernelProductTransport
/-!
# Monotonicity

Bamler Cor_conj_HK_monotone: the canonical metric variance plus Hn times time is nondecreasing
for two smooth nonnegative conjugate heat probability families on a closed super-Ricci flow.
Existence of the same kernel is a separate explicit hypothesis. Together with KernelBound this
proves the two components of ER-VAR-monotonicity (EntropyRevision iteration136).
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bamler's variance monotonicity for two actual smooth nonnegative conjugate
heat probability families. Heat-kernel existence remains an explicit separate input. -/
theorem IsConjugateHeatProbability.metricVariance_mono
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    {k₁ k₂ : ℝ → M → ℝ} {ν₁ ν₂ : ℝ → ProbabilityMeasure M}
    (hν₁ : IsConjugateHeatProbability g a b k₁ ν₁)
    (hν₂ : IsConjugateHeatProbability g a b k₂ ν₂)
    (hg : MetricFamilyLocallySmoothOn g a b) (hK : IsEvolvingHeatKernel g a b K)
    (hSR : ∀ r ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (g r) x v v ≤ deriv (fun q => (g q).inner x v v) r)
    (hab : a < b) :
    (riemannianMetricVariance (g a) (ν₁ a : Measure M) (ν₂ a : Measure M)).toReal +
      (4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) * a ≤
    (riemannianMetricVariance (g b) (ν₁ b : Measure M) (ν₂ b : Measure M)).toReal +
      (4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) * b := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let φ : M × M → ℝ := fun p => (riemannianEDistOf (g a) p.1 p.2).toReal ^ 2
  let ψ : M × M → ℝ := fun p => (riemannianEDistOf (g b) p.1 p.2).toReal ^ 2
  have hφ : Continuous φ := by
    let : PseudoMetricSpace M := (g a).toPseudoMetricSpace
    exact (continuous_fst.dist continuous_snd).pow 2
  have hψ : Continuous ψ := by
    let : PseudoMetricSpace M := (g b).toPseudoMetricSpace
    exact (continuous_fst.dist continuous_snd).pow 2
  let u : M × M → ℝ := fun p => twoPointKernelEvolution g K a φ b p.1 p.2
  have hu : Continuous u :=
    (hK.continuousOn_twoPointKernelEvolution le_rfl hab φ hφ).comp_continuous
    (continuous_const.prodMk continuous_id) (fun p => ⟨⟨hab.le,le_rfl⟩,mem_univ p⟩)
  let μ := (ν₁ b : Measure M).prod (ν₂ b : Measure M)
  let C : ℝ := (4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) * (b-a)
  have hiu := hu.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hiψ := hψ.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hcmp := integral_mono hiu (hiψ.add (integrable_const C))
    (fun p => hK.twoPoint_distance_sq_bound hg hSR le_rfl hab.le le_rfl p.1 p.2)
  change (∫ p, u p ∂μ) ≤ ∫ p, ψ p + C ∂μ at hcmp
  rw [integral_add hiψ (integrable_const C)] at hcmp
  have hC : (∫ _ : M × M, C ∂μ) = C := by simp [μ]
  rw [hC] at hcmp
  rw [riemannianMetricVariance_toReal_eq_integral_prod_sq,
    riemannianMetricVariance_toReal_eq_integral_prod_sq]
  have he := hν₁.twoPointKernelEvolution_transport hν₂ hg hK hab φ hφ
  change (∫ p, φ p ∂(ν₁ a : Measure M).prod (ν₂ a : Measure M)) +
      (4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) * a ≤
    (∫ p, ψ p ∂μ) + (4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) * b
  change (∫ p, φ p ∂(ν₁ a : Measure M).prod (ν₂ a : Measure M)) = ∫ p, u p ∂μ at he
  rw [he]
  dsimp only [C] at hcmp
  linarith
end RicciFlow.Analysis.Heat.Evolving
