/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScaleNormalizedWeakStratum
import RicciFlow.Bamler.Structure.ScaleNormalizedPreparationCover

/-! # Covering a selfsimilar scale of the normalized quantitative stratum -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The good-scale step in the normalized quantitative-stratification
argument. Every chosen subset of a stratum on which the current scale
is selfsimilar has a C(n,Y)*sigma^-k smaller-ball cover, with centers
in that same subset. The scale lies strictly between the stratum's
endpoints, and all physical kernel-domain conditions are retained. -/
theorem exists_finset_selfsimilar_scaleNormalized_stratum_cover
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y ε σ r₁ : ℝ} {r₂ : ℝ≥0∞} (k : ℕ) (o : M × ℝ)
    (r : ℝ≥0) (hr : 0 < (r : ℝ)) (hr₁ : r₁ < r) (hr₂ : ENNReal.ofReal r < r₂)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hsmall : δ ≤ parabolicPreparationSelfsimilarThreshold (Module.finrank ℝ E) Y ε σ)
    (Q : Set (M × ℝ))
    (hQ : Q ⊆ scaleNormalizedWeakQuantitativeStratum S K ε k r₁ r₂ ∩
      kernelParabolicBall hK o r)
    (hss : ∀ z ∈ Q, IsAlmostSelfsimilar S K z.2 δ r z.1)
    (hanchor : ∀ z ∈ Q,
      -Y ≤ pointedNashEntropy S.base.metric K (z.2 - (r : ℝ) ^ 2) z.2 z.1)
    (ha : ∀ z ∈ Q, a ≤ splittingStart z.2 δ r) :
    let R : ℝ≥0 := ⟨σ, hσ.1.le⟩ * r
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ parabolicPreparationCardinalityThreshold (Module.finrank ℝ E) Y *
        (σ⁻¹) ^ k ∧ Q ⊆ ⋃ x ∈ u, kernelParabolicBall hK x R := by
  have hδε : δ ≤ ε := hsmall.trans ((min_le_left _ _).trans (min_le_left _ _))
  apply exists_finset_scaleNormalized_preparation_subset_cover k o r hr hS hK hg
    hflow hcarrier hε hσ hsmall Q _ hanchor ha
  intro z hz
  exact ⟨mem_scaleNormalizedSplittingPreparationSet_of_mem_stratum (hQ hz).1
    (hss z hz) hδε hε.2 hr₁ hr₂, (hQ hz).2⟩

end RicciFlow.Bamler.Structure
