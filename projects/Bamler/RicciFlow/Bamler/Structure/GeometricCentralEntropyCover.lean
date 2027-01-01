/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.GeometricEntropyCover
import RicciFlow.Bamler.Entropy.ParabolicBallLower

/-! # Geometric stratum covers from one central entropy bound

The entropy adjustment and all exceptional scales are constructed from
original flow data. This is the geometric-scale stage of the explicitly
normalized variant of `Prop_Quantitative_Strat_preliminary`.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A single entropy bound at the original center gives finite covers
at every geometric terminal scale, with the explicit polynomial-geometric
cardinality bound. No pointwise entropy or exceptional-scale data are supplied. -/
theorem exists_finset_geometric_stratum_cover_of_central_entropy
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y ε σ r₁ : ℝ} (k : ℕ) (o : M × ℝ) (R : ℝ≥0) (hR : 0 < (R : ℝ))
    (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ parabolicPreparationSelfsimilarThreshold (Module.finrank ℝ E)
      (parabolicBallNashLowerBudget (Module.finrank ℝ E) Y) ε σ)
    (m : ℕ) (hr₁ : r₁ < σ ^ m * R) (Q : Set (M × ℝ))
    (hQ : Q ⊆ scaleNormalizedWeakQuantitativeStratum S K ε k
      r₁ (ENNReal.ofReal (ε * R)) ∩ kernelParabolicBall hK o R)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (o.2 - (R : ℝ) ^ 2) o.2 o.1)
    (hao : a ≤ o.2 - 2 * (R : ℝ) ^ 2) :
    let σ₀ : ℝ≥0 := ⟨σ, hσ.1.le⟩
    let L := geometricWindowLength σ (min δ (ε / 2))
    let q := L + selfsimilarBadScaleBound (Module.finrank ℝ E)
      (parabolicBallNashLowerBudget (Module.finrank ℝ E) Y) δ σ
    let G := max 1 (parabolicPreparationCardinalityThreshold (Module.finrank ℝ E)
      (parabolicBallNashLowerBudget (Module.finrank ℝ E) Y) *
      (σ⁻¹) ^ k)
    let H := max 1 (transportCoveringConstant (Module.finrank ℝ E) 1 1 1 1 /
      σ ^ (Module.finrank ℝ E + 2))
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ ((q + 1) * (m + 1) ^ q : ℕ) * H ^ (q + 1) * G ^ m ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (σ₀ ^ (m + 1) * R) := by
  apply exists_finset_geometric_stratum_cover_of_entropy k o R hR hσ hδ
    hS hK hg hflow hcarrier hε hsmall m hr₁ Q hQ
  · intro z hz
    apply pointedNashEntropy_ge_of_mem_kernelParabolicBall S hS hK hg hflow hcarrier
      o z R hR hao (hQ hz).2 ⟨mul_pos hσ.1 hR, ?_⟩ hN
    have hh := mul_le_mul_of_nonneg_right hσ.2 R.coe_nonneg
    linarith only [hh]
  · exact hao

end RicciFlow.Bamler.Structure
