/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.LocalEuclideanGH
import RicciFlow.CheegerJiangNaber.Necks.RadiusFloor
import RicciFlow.CheegerJiangNaber.Necks.FiniteCenters
import RicciFlow.CheegerJiangNaber.Necks.PackingAtoms

/-! Positive center radii and interior finiteness for smooth singular-rank
necks. The strict rank inequality is essential: the endpoint `k=n` is not
covered. No global radius floor or packing estimate is assumed. -/

noncomputable section
open Set Metric MeasureTheory Manifold Filter
open scoped NNReal ENNReal Manifold ContDiff Topology

namespace CheegerJiangNaber
open DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Every center radius is positive in a smooth singular-rank neck. A
zero-radius center would be excluded from a symmetry test that its actual
Euclidean small-scale geometry satisfies. No Ricci or packing bound is used. -/
theorem smooth_neck_radius_pos
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} (hkn : k < Module.finrank ℝ E) {δ : ℝ≥0} (hδ : 0 < δ)
    {η : ℝ} (hη : 0 < η) {p : M} :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p, ∀ x : N.centers, 0 < N.radius x := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N x
  by_contra hpos
  have hxzero : N.radius x = 0 := le_antisymm (le_of_not_gt hpos) bot_le
  obtain ⟨R, hR, hmodel⟩ := exists_radius_ghDistClosedBalls_lt_euclidean g hg x hη
  have hδinv : 0 < (δ : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hδ)
  let r : ℝ≥0 := ⟨min R (δ : ℝ)⁻¹, (lt_min hR hδinv).le⟩
  have hr : 0 < r := lt_min hR hδinv
  have hrR : (r : ℝ) ≤ R := min_le_left _ _
  have hrδ : r ≤ δ⁻¹ := by exact_mod_cast (min_le_right R (δ : ℝ)⁻¹)
  have hsym : IsQuantitativelySymmetric (k + 1) η r (x : M) :=
    Metric.isQuantitativelySymmetric_of_euclidean_ghDist (by omega) (hmodel r hr hrR)
  exact N.not_more_symmetric x r hr (by rw [hxzero]; exact bot_le) hrδ hsym

/-- Smooth singular-rank necks have a positive common radius floor on every
interior closed center buffer. The floor is local and can depend on the neck. -/
theorem smooth_neck_exists_positive_radius_floor
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} (hkn : k < Module.finrank ℝ E) {δ : ℝ≥0} (hδ : 0 < δ)
    {η : ℝ} (hη : 0 < η) {p : M} {R : ℝ} (hR : R < 2) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p,
      ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ x : N.centers, (x : M) ∈ closedBall p R →
        ℓ ≤ (N.radius x : ℝ) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N
  exact N.exists_positive_radius_floor hR (fun x _ => smooth_neck_radius_pos g hg hkn hδ hη N x)

/-- Interior center truncations of a smooth singular-rank neck are finite.
No global radius floor or provisional packing bound is assumed. -/
theorem smooth_neck_finite_centers_inter_closedBall
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} (hkn : k < Module.finrank ℝ E) {δ : ℝ≥0} (hδ : 0 < δ)
    {η : ℝ} (hη : 0 < η) {p : M} {R : ℝ} (hR : R < 2) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p,
      (N.centers ∩ closedBall p R).Finite := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N
  obtain ⟨ℓ, hℓ, hfloor⟩ := smooth_neck_exists_positive_radius_floor g hg hkn hδ hη hR N
  have hτ : 0 < (neckTau (Module.finrank ℝ E) : ℝ) := by
    exact_mod_cast neckTau_pos (Module.finrank ℝ E)
  apply Set.finite_of_subset_compact_of_dist_separation (isCompact_closedBall p R)
    inter_subset_right (mul_pos (sq_pos_of_pos hτ) hℓ)
  intro x hx y hy hxy
  have hsep := N.scaled_radius_le_dist_of_positive_center ⟨x, hx.1⟩
    ⟨⟨y, hy.1⟩, smooth_neck_radius_pos g hg hkn hδ hη N ⟨y, hy.1⟩⟩
    (fun h => hxy (congrArg Subtype.val h))
  exact (mul_le_mul_of_nonneg_left (hfloor ⟨x, hx.1⟩ hx.2) (sq_nonneg _)).trans hsep

/-- Every interior closed ball has finite actual packing mass in a smooth
singular-rank neck, before imposing the provisional packing bounds S3. The
proof uses positive-center isolation and compactness, not a uniform estimate. -/
theorem smooth_neck_packingMeasure_closedBall_lt_top
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {k : ℕ} (hkn : k < Module.finrank ℝ E) {δ : ℝ≥0} (hδ : 0 < δ)
    {η : ℝ} (hη : 0 < η) {p : M} {R : ℝ} (hR : R < 2) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ N : NeckGeometry (Module.finrank ℝ E) k δ η p,
      neckPackingMeasure k N.centers N.radius (closedBall p R) < ⊤ := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro N
  rw [← measure_inter_conull N.packingMeasure_compl_centers, inter_comm]
  apply (N.compact_centers_inter_closedBall hR).measure_lt_top_of_nhdsWithin
  intro x hx
  obtain ⟨t, ht, hm⟩ := N.exists_ball_packingMeasure_lt_top_of_positive ⟨x, hx.1⟩
    (smooth_neck_radius_pos g hg hkn hδ hη N ⟨x, hx.1⟩)
  exact ⟨ball x t, nhdsWithin_le_nhds (ball_mem_nhds x ht), hm⟩

end CheegerJiangNaber
