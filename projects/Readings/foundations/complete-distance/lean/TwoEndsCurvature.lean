/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Comparison.Splitting.TwoEndsScalarBound
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
import DifferentialGeometry.Geometry.Curvature.Product
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Ends and the upper scalar-curvature bound

A complete nonnegatively Ricci-curved manifold with unbounded scalar
curvature has exactly one end. On a product with a flat line the scalar
range equals the range on the cross-section. A fixed King–Rosenau slice
supplies the numerical example in the book.
-/

noncomputable section

open Bundle Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Topology
open scoped ContDiff Manifold

namespace RicciFlow.TwoEndsCurvature

section Product

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [BoundarylessManifold I N]

/-- The scalar values attained anywhere on the product are exactly the
values on its Riemannian cross-section, even if it is noncompact. -/
theorem scalar_range_on_product_line (g : SmoothRiemannianMetric I N) :
    range (fun x : N × ℝ =>
      metricScalarAt (I := I.prod 𝓘(ℝ, ℝ)) (g.prod (euclideanMetric (E := ℝ))) x) =
      range (metricScalarAt (I := I) g) := by
  have zero (s : ℝ) : metricScalarAt (euclideanMetric (E := ℝ)) s = 0 :=
    metricScalarAt_eq_zero_of_finrank_le_one (euclideanMetric (E := ℝ)) (by simp) s
  ext r
  constructor
  · rintro ⟨⟨p, s⟩, hr⟩
    refine ⟨p, ?_⟩
    simpa only [metricScalarAt_productMetric, zero, add_zero] using hr
  · rintro ⟨p, rfl⟩
    refine ⟨(p, 0), ?_⟩
    simp only [metricScalarAt_productMetric, zero, add_zero]

/-- On a compact nonempty cross-section the upper bound is attained both
on the cross-section and on the entire infinite product. -/
theorem compact_factor_attains_scalar_max [CompactSpace N] [Nonempty N]
    (g : SmoothRiemannianMetric I N) :
    ∃ p : N, IsGreatest (range (fun x : N × ℝ =>
      metricScalarAt (I := I.prod 𝓘(ℝ, ℝ)) (g.prod (euclideanMetric (E := ℝ))) x))
      (metricScalarAt g p) := by
  rw [scalar_range_on_product_line]
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := N))
    (metricScalar_smooth g).continuous.continuousOn
  exact ⟨p, mem_range_self p, fun _ ⟨x, hx⟩ => hx ▸ hp (mem_univ x)⟩

end Product

section Complete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A complete connected manifold of nonnegative Ricci curvature on which
scalar curvature is unbounded above has exactly one end. -/
theorem unbounded_scalar_has_one_end (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (hRic : ∀ x : M, ∀ v : TangentSpace I x, 0 ≤ ricciTensor g x v v)
    (hhigh : ∀ C : ℝ, ∃ x : M, C < metricScalarAt g x) :
    HasExactlyEnds M 1 := by
  classical
  constructor
  · obtain ⟨p, _⟩ := hhigh 0
    refine ⟨∅, isCompact_empty, fun _ => p, by simp, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    intro i hcompact
    rw [compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ,
      closure_univ] at hcompact
    obtain ⟨C, hC⟩ := hcompact.bddAbove_image (metricScalar_smooth g).continuous.continuousOn
    obtain ⟨x, hx⟩ := hhigh C
    exact hx.not_ge (hC (mem_image_of_mem _ (mem_univ x)))
  · intro htwo
    obtain ⟨C, hC⟩ := exists_metricScalarAt_le_of_nonnegative_ricci_of_two_ends
      g hcomplete hRic htwo
    obtain ⟨x, hx⟩ := hhigh C
    exact hx.not_ge (hC x)

end Complete

/-- The complete range of the latitude expression on a closed slice, with
the lower value at the equator and upper value at either pole. -/
theorem latitude_extremes (T : ℝ) (hT : 0 < T) (s : ℝ) (hs : |s| ≤ 1) :
    1 / Real.sinh T ≤ Real.cosh (T * s) / Real.sinh T ∧
    Real.cosh (T * s) / Real.sinh T ≤ Real.cosh T / Real.sinh T := by
  have hD : 0 < Real.sinh T := Real.sinh_pos_iff.mpr hT
  refine ⟨div_le_div_of_nonneg_right (Real.one_le_cosh _) hD.le, ?_⟩
  apply div_le_div_of_nonneg_right _ hD.le
  apply Real.cosh_le_cosh.mpr
  rw [abs_mul, abs_of_pos hT]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hT.le

/-- The two actual values in the example at backward time log 2. -/
theorem pictured_equator_and_pole :
    1 / Real.sinh (Real.log 2) = 4 / 3 ∧
    Real.cosh (Real.log 2) / Real.sinh (Real.log 2) = 5 / 3 := by
  rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

end RicciFlow.TwoEndsCurvature
