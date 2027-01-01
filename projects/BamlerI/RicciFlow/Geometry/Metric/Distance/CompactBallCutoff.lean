/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Distance.TruncatedSetWeight
import RicciFlow.Geometry.Operator.Gradient.ReferenceLipschitzBound

/-! # Compact intrinsic distance cutoffs with exact radius-gap cost -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.Geometry.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [PreconnectedSpace M]

/-- The clipped affine distance profile is one on the inner closed ball, has
compact support in the outer closed ball, and has exact squared-gradient cost
at most the inverse squared radius gap. No cut-locus differentiability is
assumed. Compactness of the actual outer ball is the only completeness input. -/
theorem exists_compact_ball_distance_cutoff
    (g : SmoothRiemannianMetric I M) (o : M) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hcompact : IsCompact {x : M | riemannianEDistOf g o x ≤ ENNReal.ofReal R}) :
    ∃ w : M → ℝ,
      (∀ x, w x ∈ Icc 0 1) ∧
      (∀ x, (riemannianEDistOf g o x).toReal ≤ r → w x = 1) ∧
      tsupport w ⊆ {x : M | riemannianEDistOf g o x ≤ ENNReal.ofReal R} ∧
      HasCompactSupport w ∧
      (∀ α : M, LocallyLipschitzOn (extChartAt I α).target
        (w ∘ (extChartAt I α).symm)) ∧
      (∀ x y, edist (w x) (w y) ≤ ENNReal.ofReal ((R - r)⁻¹) * riemannianEDistOf g x y) ∧
      (∀ x, g.inner x (gradientFun g w x) (gradientFun g w x) ≤ (R - r)⁻¹ ^ 2) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : MetricSpace M := EMetricSpace.toMetricSpace (fun x y => riemannianEDistOf_ne_top g x y)
  have hgap : 0 < R - r := sub_pos.mpr hrR
  let L : ℝ≥0 := ⟨(R - r)⁻¹, (inv_pos.mpr hgap).le⟩
  let f (x : M) := (R - dist x o) * (R - r)⁻¹
  let w (x : M) := max (min (f x) 1) 0
  have hf : LipschitzWith L f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hd := (LipschitzWith.dist_left o).dist_le_mul x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hd
    change |(R - dist x o) * (R - r)⁻¹ - (R - dist y o) * (R - r)⁻¹| ≤ _
    have heq : (R - dist x o) * (R - r)⁻¹ - (R - dist y o) * (R - r)⁻¹ =
        (dist y o - dist x o) * (R - r)⁻¹ := by ring
    rw [heq, abs_mul, abs_of_nonneg (inv_pos.mpr hgap).le, abs_sub_comm]
    change _ ≤ (R - r)⁻¹ * dist x y
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hd (inv_pos.mpr hgap).le
  have hw : LipschitzWith L w := (hf.min_const 1).max_const 0
  have hdist (x : M) : (riemannianEDistOf g o x).toReal = dist x o := by
    change dist o x = dist x o
    exact dist_comm _ _
  have hball (x : M) : riemannianEDistOf g o x ≤ ENNReal.ofReal R ↔ dist x o ≤ R := by
    change edist o x ≤ ENNReal.ofReal R ↔ _
    rw [edist_le_ofReal (hr.trans hrR.le), dist_comm]
  have hz (x : M) (hx : R < dist x o) : w x = 0 := by
    have hf0 : f x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le)
      (inv_pos.mpr hgap).le
    exact max_eq_right ((min_le_left _ _).trans hf0)
  have hsupport : tsupport w ⊆ Metric.closedBall o R := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra hn
    exact hx (hz x (lt_of_not_ge hn))
  have hsupport' : tsupport w ⊆ {x : M | riemannianEDistOf g o x ≤ ENNReal.ofReal R} :=
    fun x hx => (hball x).2 (hsupport hx)
  have hL : (L : ℝ≥0∞) = ENNReal.ofReal ((R - r)⁻¹) :=
    ENNReal.ofReal_coe_nnreal.symm
  refine ⟨w, ?_, ?_, hsupport', hcompact.of_isClosed_subset (isClosed_tsupport w) hsupport',
    Analysis.Integration.Measure.locallyLipschitzOn_chart_of_distance_bound g hw, ?_, ?_⟩
  · intro x
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
  · intro x hx
    rw [hdist x] at hx
    have hf1 : 1 ≤ f x := by
      dsimp only [f]
      rw [← div_eq_mul_inv, le_div_iff₀ hgap]
      linarith only [hx]
    simp only [w, min_eq_right hf1, max_eq_left zero_le_one]
  · intro x y
    change edist (w x) (w y) ≤ ENNReal.ofReal ((R - r)⁻¹) * edist x y
    rw [← hL]
    exact hw x y
  · intro x
    have h := RicciFlow.Geometry.Operator.gradient_sq_le_of_reference_lipschitz
      g g zero_lt_one (fun _ _ => by rw [one_mul]) hw x
    change _ ≤ (L : ℝ) ^ 2
    simpa only [one_mul] using h

end RicciFlow.Geometry.Metric
