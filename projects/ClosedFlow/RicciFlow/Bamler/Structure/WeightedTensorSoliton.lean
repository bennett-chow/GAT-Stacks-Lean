/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarDoubledTensorEnergy
import RicciFlow.Bamler.Entropy.PointedSolitonInterpolation

/-! # The weighted tensor almost-soliton identity -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- An explicit vanishing modulus for the weighted tensor error on a
fixed target band. -/
def weightedTensorSolitonError (n : ℕ) (Y ε δ : ℝ) : ℝ :=
  Real.sqrt δ * (selfsimilarWeightedTensorBound n Y ε + 1)

theorem tendsto_weightedTensorSolitonError_zero (n : ℕ) (Y ε : ℝ) :
    Filter.Tendsto (weightedTensorSolitonError n Y ε) (𝓝 0) (𝓝 0) := by
  have hh : Continuous (weightedTensorSolitonError n Y ε) :=
    Real.continuous_sqrt.mul continuous_const
  simpa only [weightedTensorSolitonError, Real.sqrt_zero, zero_mul] using hh.tendsto 0

/-- An explicit threshold for the first weighted almost-soliton identity. -/
def weightedTensorSolitonThreshold (n : ℕ) (Y ε : ℝ) : ℝ :=
  min (ε / 2) ((ε / (selfsimilarWeightedTensorBound n Y ε + 1)) ^ 2)

theorem weightedTensorSolitonThreshold_pos (n : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < weightedTensorSolitonThreshold n Y ε := by
  unfold weightedTensorSolitonThreshold
  have hc := selfsimilarWeightedTensorBound_nonneg n Y ε
  positivity

theorem weightedTensorSolitonError_le_of_le_threshold
    (n : ℕ) (Y : ℝ) {δ ε : ℝ} (hε : 0 < ε)
    (hsmall : δ ≤ weightedTensorSolitonThreshold n Y ε) :
    weightedTensorSolitonError n Y ε δ ≤ ε := by
  have hc := selfsimilarWeightedTensorBound_nonneg n Y ε
  have hd : 0 < selfsimilarWeightedTensorBound n Y ε + 1 := by positivity
  have hsq : δ ≤ (ε / (selfsimilarWeightedTensorBound n Y ε + 1)) ^ 2 :=
    hsmall.trans (min_le_right _ _)
  have hroot := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (div_nonneg hε.le hd.le)] at hroot
  exact (le_div_iff₀ hd).mp hroot

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual weighted tensor error is integrable and controlled by an
explicit vanishing modulus. The only geometric bound beyond selfsimilarity
is the original Nash anchor. -/
theorem IsAlmostSelfsimilar.weighted_tensor_error_integrable_and_le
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
    let F := fun t => ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x *
      Real.exp (α * kernelPotential S.family.metric K t T p x)
        ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r), F t) ≤
        weightedTensorSolitonError (Module.finrank ℝ E) Y ε δ := by
  have hδε : δ ≤ ε := by linarith only [hsmall, hε.1]
  have hs : a ≤ splittingStart T ε r := ha.trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδε)
      (sq_nonneg r)) T)
  obtain ⟨hsd, hdT⟩ := splitting_time_order (T := T) hε.1 hε.2 h.radius_pos
  have hB : Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆ J.carrier :=
    (Icc_subset_Icc hs hdT.le).trans hcarrier
  have hFc := integral_exp_kernelPotential_soliton_energy_continuousOn S hS hK hg hs
    hsd hdT hTb hB p α
  refine ⟨hFc.integrableOn_Icc, ?_⟩
  have h2 := (h.doubled_weight_tensor_energy_integrable_and_le hS hK hg ha hTb hflow hcarrier
    hε hsmall hα hanchor).2
  have h0 := h.integral_tensor_defect_le hS hK hg ha hTb hδε hε.2
  have hroot : 0 < Real.sqrt δ := Real.sqrt_pos.mpr h.epsilon_pos
  have hy := integral_exp_kernelPotential_soliton_energy_le_young S hS hK hg hs hsd hdT hTb
    hB p α hroot
  have hh := hy.trans (add_le_add (mul_le_mul_of_nonneg_left h2 hroot.le)
    (div_le_div_of_nonneg_right h0 (by positivity)))
  have hcancel : δ / (4 * Real.sqrt δ) = Real.sqrt δ / 4 := by
    have hsq := Real.sq_sqrt h.epsilon_pos.le
    field_simp [hroot.ne']
    nlinarith only [hsq]
  rw [hcancel] at hh
  exact hh.trans (by
    dsimp only [weightedTensorSolitonError]
    nlinarith only [hroot.le])

/-- The epsilon conclusion of `eq_alm_ss_identity_1`, on the exact source
time band at arbitrary radius and base time. -/
theorem IsAlmostSelfsimilar.integral_exp_tensor_error_le_of_le_threshold
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ weightedTensorSolitonThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
      ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x *
        Real.exp (α * kernelPotential S.family.metric K t T p x)
          ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε :=
  (h.weighted_tensor_error_integrable_and_le hS hK hg ha hTb hflow hcarrier hε
    (hsmall.trans (min_le_left _ _)) hα hanchor).2.trans
      (weightedTensorSolitonError_le_of_le_threshold (Module.finrank ℝ E) Y hε.1 hsmall)

end RicciFlow.Bamler.Structure
