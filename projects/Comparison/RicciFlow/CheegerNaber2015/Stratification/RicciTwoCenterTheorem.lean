/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.RicciScaledNets

/-! The centered two-neighborhood cone-splitting estimate on all original Riemannian scales. -/

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff NNReal

universe u v w

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Centered form of the CN13 two-center lemma used in Theorem 7.4. The same positive tolerance
works on every radius 0<r≤1, with no absolute volume lower bound. Both given maps, the separation
from the first axis, and the final GH test are taken on the original manifold. -/
theorem exists_ricci_coneSplitting_tolerance_at_all_scales (k : ℕ) {κ L τ ψ : ℝ}
    (hκ : 0 ≤ κ) (hL : 2 < L) (hτ : 0 < τ) (hψ : 0 < ψ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ψ ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g),
      RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(κ ^ 2))) →
      ∀ (p q : M) (r : ℝ≥0), 0 < r → r ≤ 1 →
      letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
      letI : PseudoMetricSpace M := g.toPseudoMetricSpace
      letI : MetricSpace M := .ofT0PseudoMetricSpace M
      letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
      dist q p ≤ r →
      ∀ (A : Type v) [MetricSpace A] [CompactSpace A] (B : Type w) [MetricSpace B] [CompactSpace B]
      (F : closedBall (SplitCone.vertex : SplitCone k A) (L * r) → closedBall p (L * r))
      (G : closedBall (EuclideanCone.vertex : EuclideanCone B) (L * r) → closedBall q (L * r)),
      IsBasedBallApproximation (mul_nonneg (by linarith) r.property) F (ε * r) →
      IsBasedBallApproximation (mul_nonneg (by linarith) r.property) G (ε * r) →
      (∀ a (ha : SplitCone.axis a ∈ closedBall (SplitCone.vertex : SplitCone k A) (L * r)),
        τ * r ≤ dist (F ⟨SplitCone.axis a, ha⟩).val q) →
      IsQuantitativelySymmetric (k + 1) ψ r p := by
  obtain ⟨ε, hε, hεψ, H⟩ := exists_coneSplitting_tolerance_at_scale.{u,v,w} k
    (ricciUnitScaleCoverBound (Module.finrank ℝ E) κ) hL hτ hψ
  refine ⟨ε, hε, hεψ, ?_⟩
  intro M tm cm sm t2 tt sc co g hg hRic p q r hr hr₁
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  intro hpq
  exact H M p q r hr hpq fun s hs => hasBallNet_scaled_of_ricci_lower g hg p hκ hRic hs hr hr₁

end DifferentialGeometry
