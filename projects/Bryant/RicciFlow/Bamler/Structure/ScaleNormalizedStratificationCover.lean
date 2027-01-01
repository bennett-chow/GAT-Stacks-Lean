/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.GeometricCentralEntropyCover
import RicciFlow.Analysis.SpecialFunctions.GeometricCoverBounds

/-! # Preliminary quantitative stratification with normalized staticity

The explicitly corrected variant of Bamler III
`Prop_Quantitative_Strat_preliminary` on compact connected positive-dimensional
boundaryless flows and regular certified slabs, for 0 < epsilon < 1.
The constant is chosen from dimension, entropy budget and epsilon only.
The original printed staticity predicate is not silently replaced.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

private def coverContraction (n : ℕ) (Y ε : ℝ) : ℝ :=
  geometricContraction (parabolicPreparationCardinalityThreshold n
    (parabolicBallNashLowerBudget n Y)) ε

private def coverTolerance (n : ℕ) (Y ε : ℝ) : ℝ :=
  min (1 / 2) (parabolicPreparationSelfsimilarThreshold n
    (parabolicBallNashLowerBudget n Y) ε (coverContraction n Y ε) / 2)

private def coverExceptionCount (n : ℕ) (Y ε : ℝ) : ℕ :=
  geometricWindowLength (coverContraction n Y ε) (min (coverTolerance n Y ε) (ε / 2)) +
    selfsimilarBadScaleBound n (parabolicBallNashLowerBudget n Y)
      (coverTolerance n Y ε) (coverContraction n Y ε)

/-- The preliminary covering constant depends only on dimension, the
original central entropy bound and epsilon. In particular it is independent
of the stratum index, physical radius, target radius and flow. -/
def scaleNormalizedStratificationCoverConstant (n : ℕ) (Y ε : ℝ) : ℝ :=
  let σ := coverContraction n Y ε
  let q := coverExceptionCount n Y ε
  let H := max 1 (transportCoveringConstant n 1 1 1 1 / σ ^ (n + 2))
  ((q : ℝ) + 1) * H ^ (q + 1) * polynomialGeometricBound q (σ ^ (ε / 2))

theorem scaleNormalizedStratificationCoverConstant_pos (n : ℕ) (Y : ℝ)
    {ε : ℝ} (hε : 0 < ε) : 0 < scaleNormalizedStratificationCoverConstant n Y ε := by
  have hσ := (geometricContraction_spec
    (parabolicPreparationCardinalityThreshold n (parabolicBallNashLowerBudget n Y)) hε).1.1
  have hB := polynomialGeometricBound_pos (coverExceptionCount n Y ε)
    (Real.rpow_pos_of_pos hσ (ε / 2)).le
  exact mul_pos (mul_pos (by positivity) (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _)) hB

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Every chosen subset of the normalized weak stratum in an actual P-star
ball has a cover centered in that subset with the sharp preliminary
k+epsilon exponent. Only the original central entropy bound and original
past buffer are supplied. Empty/infinite subsets and every natural index
are allowed. This is the explicitly normalized-staticity variant. -/
theorem exists_finset_scaleNormalized_stratum_cover
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b Y ε : ℝ} (k : ℕ) (o : M × ℝ) (R τ : ℝ≥0) (hR : 0 < (R : ℝ))
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) ε)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (Q : Set (M × ℝ))
    (hQ : Q ⊆ scaleNormalizedWeakQuantitativeStratum S K ε k
      ((τ : ℝ) * R) (ENNReal.ofReal (ε * R)) ∩ kernelParabolicBall hK o R)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (o.2 - (R : ℝ) ^ 2) o.2 o.1)
    (hao : a ≤ o.2 - 2 * (R : ℝ) ^ 2) :
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ scaleNormalizedStratificationCoverConstant (Module.finrank ℝ E) Y ε *
        (τ : ℝ) ^ (-(k : ℝ) - ε) ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (τ * R) := by
  let n := Module.finrank ℝ E
  let Y' := parabolicBallNashLowerBudget n Y
  let σ := coverContraction n Y ε
  let δ := coverTolerance n Y ε
  let q := coverExceptionCount n Y ε
  let G := max 1 (parabolicPreparationCardinalityThreshold n Y' * (σ⁻¹) ^ k)
  let H := max 1 (transportCoveringConstant n 1 1 1 1 / σ ^ (n + 2))
  have hspec := geometricContraction_spec (parabolicPreparationCardinalityThreshold n Y') hε.1
  have hσ : σ ∈ Ioc (0 : ℝ) (1 / 2) := hspec.1
  let σ₀ : ℝ≥0 := ⟨σ, hσ.1.le⟩
  have hσ' : σ ∈ Ioo (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans_lt (by norm_num)⟩
  have hthreshold := parabolicPreparationSelfsimilarThreshold_pos n Y' hε.1 hσ.1
  have hδ : δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (half_pos hthreshold), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hsmall : δ ≤ parabolicPreparationSelfsimilarThreshold n Y' ε σ :=
    (min_le_right _ _).trans (half_le_self hthreshold.le)
  obtain ⟨m, hlow, hhigh⟩ := exists_geometric_scale_bracket hσ' ⟨hτ.1, hτ.2.trans hε.2⟩
  obtain ⟨u, huQ, hcard, hcover⟩ := exists_finset_geometric_stratum_cover_of_central_entropy
    k o R hR hσ hδ hS hK hg hflow hcarrier hε hsmall m
    (mul_lt_mul_of_pos_right hhigh hR) Q hQ hN hao
  refine ⟨u, huQ, ?_, ?_⟩
  · have hpoly := polynomial_geometric_cover_bound q k m hσ' hτ.1 hε.1 hhigh.le hspec.2
    have hcoeff : 0 ≤ ((q : ℝ) + 1) * H ^ (q + 1) := by
      apply mul_nonneg (by positivity)
      exact pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    have hh := mul_le_mul_of_nonneg_left hpoly hcoeff
    change (u.card : ℝ) ≤ ((q + 1) * (m + 1) ^ q : ℕ) * H ^ (q + 1) * G ^ m at hcard
    apply hcard.trans
    change ((q + 1) * (m + 1) ^ q : ℕ) * H ^ (q + 1) * G ^ m ≤
      (((q : ℝ) + 1) * H ^ (q + 1) * polynomialGeometricBound q (σ ^ (ε / 2))) *
        (τ : ℝ) ^ (-(k : ℝ) - ε)
    push_cast
    calc
      _ = (((q : ℝ) + 1) * H ^ (q + 1)) * (((m : ℝ) + 1) ^ q * G ^ m) := by ring
      _ ≤ _ := by simpa only [mul_assoc] using hh
  · have hSR : ∀ t ∈ Ioo a b, ∀ (p : M) (v : TangentSpace I p),
        -2 * ricciTensor (S.base.metric t) p v v ≤
          deriv (fun s => (S.base.metric s).inner p v v) t := by
      intro t ht p v
      have hh := metricDerivAt S hS ⟨t, hflow ht⟩ p v v
      change HasDerivAt _ (-2 * metricRicciAt (S.base.metric t) p (vec2 v v)) t at hh
      simpa only [SolutionOn.family_metric,
        DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using hh.deriv.ge
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hcover hz)
    refine mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    apply kernelParabolicBall_mono hK hg hSR x
      (show σ₀ ^ (m + 1) * R ≤ τ * R by
        change σ ^ (m + 1) * (R : ℝ) ≤ (τ : ℝ) * R
        exact mul_le_mul_of_nonneg_right hlow R.coe_nonneg) _ hzx
    have ht := (kernelParabolicNeighborhood_time_bounds hK (hQ (huQ hx)).2).2.2.1
    change o.2 - (R : ℝ) ^ 2 ≤ x.2 at ht
    have hτ1 : (τ : ℝ) ≤ 1 := (hτ.2.trans hε.2).le
    have hr : (τ : ℝ) * R ≤ R := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ1 R.coe_nonneg
    have hsq := pow_le_pow_left₀ (mul_nonneg τ.coe_nonneg R.coe_nonneg) hr 2
    change a ≤ x.2 - ((τ : ℝ) * R) ^ 2
    linarith only [hao, ht, hsq]

end RicciFlow.Bamler.Structure
