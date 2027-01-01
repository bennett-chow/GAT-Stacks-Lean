/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScalarSolitonL1Threshold
import RicciFlow.Bamler.Structure.SelfsimilarScalarError
import RicciFlow.Bamler.Structure.SelfsimilarDissipation
import RicciFlow.Bamler.Structure.SelfsimilarScalarCurvature

/-! # A small Nash entropy drop implies almost selfsimilarity -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

/-- A single threshold for all three forward almost-selfsimilarity conditions. -/
def nashSelfsimilarThreshold (n : ℕ) (Y ε : ℝ) : ℝ :=
  let κ := scalarSolitonL1Threshold n (Y + 1) ε
  min (ε / ((n : ℝ) + 2)) (min (κ / 2) (κ * ε / 2))

theorem nashSelfsimilarThreshold_pos (n : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < nashSelfsimilarThreshold n Y ε := by
  have hκ := scalarSolitonL1Threshold_pos n (Y + 1) hε
  unfold nashSelfsimilarThreshold
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]

/-- The forward direction of Bamler III `Prop_NN_almost_constant_selfsimilar`,
with a positive dimension/entropy/tolerance threshold and the actual kernel. -/
theorem isAlmostSelfsimilar_of_nash_drop
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T δ ε r Y : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ r) (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ nashSelfsimilarThreshold (Module.finrank ℝ E) Y ε) (p : M)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hdrop : pointedNashEntropy S.base.metric K (T - δ * r ^ 2) T p - δ ≤
      pointedNashEntropy S.base.metric K (T - δ⁻¹ * r ^ 2) T p) :
    IsAlmostSelfsimilar S K T ε r p := by
  let n : ℝ := Module.finrank ℝ E
  let κ := scalarSolitonL1Threshold (Module.finrank ℝ E) (Y + 1) ε
  have hκ : κ ∈ Ioc (0 : ℝ) (1 / 4) :=
    ⟨scalarSolitonL1Threshold_pos _ _ hε.1, min_le_left _ _⟩
  have hκ₁ : κ ≤ 1 := hκ.2.trans (by norm_num)
  have hδn : δ * (n + 2) ≤ ε :=
    (le_div_iff₀ (by dsimp only [n]; positivity)).mp (hsmall.trans (min_le_left _ _))
  have hb : δ ≤ min (κ / 2) (κ * ε / 2) := hsmall.trans (min_le_right _ _)
  have hδκ : 2 * δ ≤ κ := by linarith only [hb.trans (min_le_left _ _)]
  have hδεκ : 2 * δ ≤ κ * ε := by linarith only [hb.trans (min_le_right _ _)]
  have hδε : 2 * δ ≤ ε := by
    nlinarith only [hδεκ, mul_le_mul_of_nonneg_right hκ₁ hε.1.le]
  have hL : δ⁻¹ * r ^ 2 ≤ T - a := by
    dsimp only [splittingStart] at ha
    linarith only [ha]
  have hstart : a ≤ splittingStart T ε r := ha.trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ hδ (by linarith only [hδε, hδ])) (sq_nonneg r)) T)
  refine ⟨hε.1, hε.2, hr, (Icc_subset_Icc hstart le_rfl).trans hcarrier, ?_, ?_, ?_⟩
  · exact (selfsimilarTensorError_le_of_nash_drop S hS hK hg hTb hflow hcarrier
      hδ hε.2 hδε hr hL p hdrop).trans (ENNReal.ofReal_le_ofReal hδε)
  · intro t ht
    have hs := selfsimilarScalarError_le_of_nash_drop S hS hK hg hTb hflow hcarrier
      hδ hε.1 hκ hδκ hδεκ hr hL p hanchor hdrop ht
    simp only [SolutionOn.family_metric]
    exact hs.trans (ENNReal.ofReal_le_ofReal
      (scalarSolitonL1Error_le_of_le_threshold _ _ hε.1 le_rfl))
  · intro t ht x
    exact scalar_lower_bound_on_selfsimilar_band S hS hflow hcarrier ha hδ hε.1 hr hδn ht x

end RicciFlow.Bamler.Structure
