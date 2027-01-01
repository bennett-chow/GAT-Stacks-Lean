/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedTraceYoung
import RicciFlow.Bamler.Structure.WeightedTensorSoliton

/-! # A vanishing normalized weighted trace error -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- The trace modulus coefficient on a fixed target band. -/
def weightedTraceSolitonConstant (n : ℕ) (Y ε : ℝ) : ℝ :=
  selfsimilarWeightedTensorBound n Y ε + 1 +
    (n : ℝ) * ε⁻¹ ^ 2 * Real.exp ((n : ℝ) + 1) / 4

theorem weightedTraceSolitonConstant_pos (n : ℕ) (Y ε : ℝ) :
    0 < weightedTraceSolitonConstant n Y ε := by
  unfold weightedTraceSolitonConstant
  have hc := selfsimilarWeightedTensorBound_nonneg n Y ε
  positivity

/-- A fourth-root modulus for the normalized weighted trace. -/
def weightedTraceSolitonError (n : ℕ) (Y ε δ : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt δ) * weightedTraceSolitonConstant n Y ε

theorem tendsto_weightedTraceSolitonError_zero (n : ℕ) (Y ε : ℝ) :
    Filter.Tendsto (weightedTraceSolitonError n Y ε) (𝓝 0) (𝓝 0) := by
  have hh : Continuous (weightedTraceSolitonError n Y ε) :=
    (Real.continuous_sqrt.comp Real.continuous_sqrt).mul continuous_const
  simpa only [weightedTraceSolitonError, Real.sqrt_zero, zero_mul] using hh.tendsto 0

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual normalized weighted trace is integrable and tends to zero
quantitatively with selfsimilarity, from the original Nash anchor alone. -/
theorem IsAlmostSelfsimilar.weighted_trace_error_integrable_and_le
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
    let F := fun t => ∫ x, |kernelSolitonTrace S.family.metric K t T p x| *
      Real.exp (α * kernelPotential S.family.metric K t T p x)
        ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      r⁻¹ ^ 2 * (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r), F t) ≤
        weightedTraceSolitonError (Module.finrank ℝ E) Y ε δ := by
  let n : ℝ := Module.finrank ℝ E
  let q := Real.sqrt (Real.sqrt δ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hsmallα : α * (5120 * (n + 2)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hα.2
  have hhalf : α ∈ Icc (0 : ℝ) (1 / 2) := by
    refine ⟨hα.1, ?_⟩
    nlinarith only [hsmallα, mul_nonneg hn hα.1]
  have hq : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h.epsilon_pos)
  have hq2 : q ^ 2 = Real.sqrt δ := Real.sq_sqrt (Real.sqrt_nonneg δ)
  obtain ⟨hi, hb⟩ := h.weighted_trace_error_integrable_and_le_young hS hK hg ha hTb
    hflow hcarrier hε hsmall hhalf (inv_pos.mpr hq)
  have hten := (h.weighted_tensor_error_integrable_and_le hS hK hg ha hTb hflow hcarrier
    hε hsmall hα hanchor).2
  have hh := hb.trans (add_le_add (mul_le_mul_of_nonneg_left hten (inv_nonneg.mpr hq.le)) le_rfl)
  refine ⟨hi, hh.trans_eq ?_⟩
  change q⁻¹ * (Real.sqrt δ * (selfsimilarWeightedTensorBound (Module.finrank ℝ E) Y ε + 1)) +
    n * ε⁻¹ ^ 2 * Real.exp (n + 1) / (4 * q⁻¹) =
      q * (selfsimilarWeightedTensorBound (Module.finrank ℝ E) Y ε + 1 +
        n * ε⁻¹ ^ 2 * Real.exp (n + 1) / 4)
  rw [← hq2]
  field_simp [hq.ne']

end RicciFlow.Bamler.Structure
