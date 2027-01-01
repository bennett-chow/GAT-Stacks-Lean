/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.Geometry

/-! Immediate geometric consequences of the actual neck data. These do not
include Ahlfors regularity or rectifiability. -/

noncomputable section
open Set Metric MeasureTheory Topology
open scoped ENNReal NNReal
universe u

namespace CheegerJiangNaber
variable {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

namespace NeckGeometry
variable (N : NeckGeometry n k δ η p)

/-- Ambient compactness is available when ambient closedness is supplied. -/
theorem compact_centers (hC : IsClosed N.centers) : IsCompact N.centers :=
  (isCompact_closedBall p 2).of_isClosed_subset hC
    (N.centers_subset.trans ball_subset_closedBall)

/-- A compact center set gives a closed variable tube and hence an open neck.
This hypothesis is explicit; local closedness alone does not prove it. -/
theorem isOpen_region (hC : IsCompact N.centers) : IsOpen N.region :=
  isOpen_ball_sdiff_variableRadiusTube N.centers N.radius
    hC N.continuous_radius p 2

theorem closed_zeroRadiusCenters (hC : IsClosed N.centers) :
    IsClosed (zeroRadiusCenters N.centers N.radius) :=
  isClosed_zeroRadiusCenters hC N.continuous_radius

/-- Local closedness is represented by an actual ambient closed extension. -/
theorem centers_eq_closed_inter_ball :
    ∃ F : Set X, IsClosed F ∧ N.centers = F ∩ ball p 2 := by
  obtain ⟨F, hF, heq⟩ := IsInducing.subtypeVal.isClosed_iff.mp N.closed_centers_in_ball
  refine ⟨F, hF, ?_⟩
  ext x
  constructor
  · intro hx
    have hO := N.centers_subset hx
    have h := congrArg (fun s : Set (ball p 2) => (⟨x, hO⟩ : ball p 2) ∈ s) heq
    exact ⟨h.mpr hx, hO⟩
  · rintro ⟨hx, hO⟩
    have h := congrArg (fun s : Set (ball p 2) => (⟨x, hO⟩ : ball p 2) ∈ s) heq
    exact h.mp hx

/-- Every strictly interior closed ball has compact center intersection. -/
theorem compact_centers_inter_closedBall {R : ℝ} (hR : R < 2) :
    IsCompact (N.centers ∩ closedBall p R) := by
  obtain ⟨F, hF, heq⟩ := N.centers_eq_closed_inter_ball
  rw [heq, inter_assoc, inter_eq_right.mpr (closedBall_subset_ball hR)]
  exact (isCompact_closedBall p R).inter_left hF

/-- The zero-radius centers are also closed in the observation ball. -/
theorem closed_zeroRadiusCenters_in_ball :
    IsClosed ((Subtype.val : ball p 2 → X) ⁻¹' zeroRadiusCenters N.centers N.radius) := by
  have he : Set.inclusion N.centers_subset '' {x : N.centers | N.radius x = 0} =
      (Subtype.val : ball p 2 → X) ⁻¹' zeroRadiusCenters N.centers N.radius := by
    ext y
    simp [zeroRadiusCenters, Subtype.ext_iff]
  rw [← he]
  exact (IsClosedEmbedding.inclusion N.centers_subset N.closed_centers_in_ball).isClosedMap
    _ (isClosed_eq N.continuous_radius continuous_const)

theorem countable_positive_centers : Countable (PositiveRadiusCenter N.centers N.radius) := by
  apply countable_positiveRadiusCenter ((neckTau n : ℝ) ^ 2)
    (sq_pos_of_pos (by exact_mod_cast neckTau_pos n))
  intro x y hxy
  exact N.disjoint (fun h => hxy (Subtype.ext h))

/-- The local center set is Borel in the ambient space. -/
theorem measurable_centers : MeasurableSet N.centers := by
  obtain ⟨F, hF, heq⟩ := N.centers_eq_closed_inter_ball
  rw [heq]
  exact hF.measurableSet.inter isOpen_ball.measurableSet

/-- The Hausdorff part of the packing measure restricts to a Borel set. -/
theorem measurable_zeroRadiusCenters : MeasurableSet (zeroRadiusCenters N.centers N.radius) := by
  obtain ⟨F, hF, heq⟩ := N.closed_zeroRadiusCenters_in_ball.image_val
  have hs : zeroRadiusCenters N.centers N.radius ⊆ ball p 2 := by
    rintro x ⟨y, _, rfl⟩
    exact N.centers_subset y.property
  have hi : (Subtype.val : ball p 2 → X) ''
      ((Subtype.val : ball p 2 → X) ⁻¹' zeroRadiusCenters N.centers N.radius) =
      zeroRadiusCenters N.centers N.radius := by
    apply image_preimage_eq_of_subset
    simpa only [Subtype.range_coe] using hs
  rw [hi] at heq
  rw [heq]
  exact hF.measurableSet.inter isOpen_ball.measurableSet

/-- Every zero-radius center lies in the global half-open quantitative stratum
up to scale one, provided δ is at most one and positive. -/
theorem zeroRadiusCenters_subset_quantitativeStratumLT (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    zeroRadiusCenters N.centers N.radius ⊆ quantitativeStratumLT k η 0 1 X := by
  rintro x ⟨y, hy, rfl⟩ s _ hs hs1
  have hy0 : N.radius y = 0 := hy
  apply N.not_more_symmetric y s hs
  · rw [hy0]
    exact bot_le
  · exact hs1.le.trans ((one_le_inv₀ hδ).mpr hδ₁)

theorem zeroRadiusCenters_inter_ball_subset_localQuantitativeStratum
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    zeroRadiusCenters N.centers N.radius ∩ ball p 1 ⊆ localQuantitativeStratum k η 0 1 p :=
  fun _ hx => ⟨hx.2, N.zeroRadiusCenters_subset_quantitativeStratumLT hδ hδ₁ hx.1⟩

end NeckGeometry

open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedRiemannianManifold.t2TangentBundle

/-- The explicit comparison-curvature witness implies the required small-δ
Ricci bound on the same approximating manifolds. -/
theorem NeckRegion.ricci_delta {v : ℝ} (N : NeckRegion n k v δ η p) (i : ℕ) :
    RicciBoundedBelow (N.presentation.manifolds i).metric
      (-((n - 1 : ℕ) : ℝ) * (δ : ℝ) ^ 2) := by
  intro x w
  have hcoef : -((n - 1 : ℕ) : ℝ) * (δ : ℝ) ^ 2 ≤
      ((n - 1 : ℕ) : ℝ) * N.geometry.comparisonCurvature := by
    have h := mul_le_mul_of_nonneg_left N.geometry.comparison_lower
      (Nat.cast_nonneg (n - 1) : (0 : ℝ) ≤ (n - 1 : ℕ))
    simpa only [mul_neg, neg_mul] using h
  exact (mul_le_mul_of_nonneg_right hcoef
    (metric_inner_self_nonneg (N.presentation.manifolds i).metric x w)).trans (N.ricci i x w)
end CheegerJiangNaber
