/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.GoodScaleCover
import RicciFlow.CheegerNaber2015.Stratification.RicciScaledNets

/-! The good-scale covering theorem directly on original Ricci-lower-bounded manifolds. -/

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff NNReal

universe u

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The dimension-sensitive good-scale refinement used in Theorem 7.4. All input charts
are on original balls. The set of covered good points may be arbitrary. -/
theorem exists_ricci_good_scale_cover_tolerance (k : ℕ) {κ γ η : ℝ}
    (hκ : 0 ≤ κ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g),
      RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(κ ^ 2))) →
      ∀ (p : M) (r : ℝ≥0), 0 < r → 4 ^ k * r ≤ 1 →
      letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
      letI : PseudoMetricSpace M := g.toPseudoMetricSpace
      letI : MetricSpace M := .ofT0PseudoMetricSpace M
      letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
      ∀ U ⊆ closedBall p r, p ∈ quantitativeStratum k η r M →
      HasBasedConeChart 0 ε ((2 * 4 ^ (k + 1)) * r) p →
      (∀ q ∈ U, HasBasedConeChart 0 ε ((2 * 4 ^ (k + 1)) * r) q) →
      HasCenteredBallCover U (γ * r) ((24 / γ) ^ k) := by
  obtain ⟨ε, hε, H⟩ := exists_good_scale_cover_tolerance.{u} k
    (ricciUnitScaleCoverBound (Module.finrank ℝ E) κ) hγ hγ₁ hη
  refine ⟨ε, hε, ?_⟩
  intro M tm cm sm t2 tt sc co g hg hRic p r hr hr₁
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  have hrle : r ≤ 1 := (le_mul_of_one_le_left (show 0 ≤ r from zero_le)
    (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 4))).trans hr₁
  apply H M p r hr hrle
  intro i hi s hs
  apply hasBallNet_scaled_of_ricci_lower g hg p hκ hRic hs
  · exact_mod_cast mul_pos (pow_pos (by norm_num : (0 : ℝ≥0) < 4) _) hr
  · exact_mod_cast (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi)
      (show (0 : ℝ≥0) ≤ r from zero_le)).trans hr₁

end DifferentialGeometry
