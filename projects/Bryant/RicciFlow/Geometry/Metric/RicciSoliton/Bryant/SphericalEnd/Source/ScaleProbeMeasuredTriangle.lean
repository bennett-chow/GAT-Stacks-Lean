/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeRoundLink
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeRoundTime
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeTripleObservation
import DifferentialGeometry.Geometry.Metric.Product.Completeness

/-! # A positive three-distance pattern in the measured round cylinder

Construct an equilateral triple on a great circle of a common horizontal
slice at backward time one. Its three intrinsic distances are `4π/3`.
The coordinates of a measured round tangent and full support then give a
strictly positive probability test without an angular integration formula.
-/
open Set Metric Real MeasureTheory Manifold Bamler
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped NNReal ENNReal Topology Manifold ContDiff RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev τ₁ : Iio (0 : ℝ) := ⟨-1, by norm_num⟩

/-- Three unit vectors in a common real two-plane with mutual angle
`2π/3`, as points of the actual three-sphere carrier. -/
theorem roundLink_exists_equilateral :
    ∃ p q r : RoundLink, ⟪(p : Euc 4), (q : Euc 4)⟫ = -(1 / 2 : ℝ) ∧
      ⟪(q : Euc 4), (r : Euc 4)⟫ = -(1 / 2 : ℝ) ∧
      ⟪(p : Euc 4), (r : Euc 4)⟫ = -(1 / 2 : ℝ) := by
  let e := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  let f := EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
  let v := fun a b : ℝ => a • e + b • f
  have hv (a b c d : ℝ) : ⟪v a b, v c d⟫ = a * c + b * d := by
    simp [v, e, f, inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left,
      EuclideanSpace.inner_single_left, mul_comm]
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  have hn (a b : ℝ) (h : a * a + b * b = 1) : v a b ∈ sphere (0 : Euc 4) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have H := (real_inner_self_eq_norm_sq (v a b)).symm.trans ((hv ..).trans h)
    nlinarith [norm_nonneg (v a b)]
  let p : RoundLink := ⟨v 1 0, hn _ _ (by norm_num)⟩
  let q : RoundLink := ⟨v (-(1 / 2)) (√3 / 2), hn _ _ (by nlinarith)⟩
  let r : RoundLink := ⟨v (-(1 / 2)) (-(√3 / 2)), hn _ _ (by nlinarith)⟩
  refine ⟨p, q, r, ?_, ?_, ?_⟩
  all_goals dsimp only [p, q, r]; rw [hv]; nlinarith

/-- At backward time one a common horizontal sphere has its radius-two
round intrinsic distance, for arbitrary endpoints. -/
theorem cylinder_time_one_horizontal_distance (p q : RoundLink) (z : ℝ) :
    (cylinderSliceEDist τ₁ (p, z) (q, z)).toReal = 2 * arccos ⟪(p : Euc 4), (q : Euc 4)⟫ := by
  let : ConnectedSpace RoundLink := Subtype.connectedSpace
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp : 1 < Module.finrank ℝ (Euc 4)))
      0 (by norm_num : 0 ≤ (1 : ℝ)))
  rw [cylinderSliceEDist, cylinderSliceMetric, Metric.cylinderMetric,
    riemannianEDistOf_prod_left, edistOf_scale, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), round_length_distance_eq_arccos]
  norm_num [τ₁]

/-- The small test window has positive actual probability on the
unquotiented measured round tangent's backward-time-one slice. -/
theorem measured_round_triangleWindow_positive
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hQ : IsRoundShrinkingCylinder Q) :
    ∃ h : (-1 : ℝ) ∈ Q.times,
      0 < tripleDistanceProbe (triangleWindowTest ⟨Real.pi, Real.pi_pos.le⟩) 1
        (Q.conjugate.probability ⟨-1, h⟩) := by
  obtain ⟨h, e, hg, _⟩ := hQ
  let t : Q.times := ⟨-1, h τ₁.2⟩
  refine ⟨t.2, ?_⟩
  obtain ⟨p, q, r, hpq, hqr, hpr⟩ := roundLink_exists_equilateral
  let P := fun x : RoundLink => e τ₁ (x, 0)
  have hcos : Real.arccos (-(1 / 2 : ℝ)) = 2 * Real.pi / 3 := by
    have hθ : Real.cos (2 * (Real.pi / 3)) = -(1 / 2 : ℝ) := by
      rw [Real.cos_two_mul, Real.cos_pi_div_three]
      norm_num
    rw [← hθ, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    ring
  have hed (x y : RoundLink) (hh : ⟪(x : Euc 4), (y : Euc 4)⟫ = -(1 / 2 : ℝ)) :
      dist (P x) (P y) = 4 * Real.pi / 3 := by
    rw [dist_edist, hg.distance, cylinder_time_one_horizontal_distance, hh, hcos]
    ring
  apply tripleDistanceProbe_pos_of_pattern _ _ _ (Q.fullSupport t) (P p, P q, P r)
  apply (triangleWindowTest_pos_iff ⟨Real.pi, Real.pi_pos.le⟩ (tripleDistances 1 (P p, P q, P r))).2
  simp only [tripleDistances, one_mul, hed p q hpq, hed q r hqr, hed p r hpr,
    and_self, mem_Ioo]
  change 5 * Real.pi / 4 < 4 * Real.pi / 3 ∧ 4 * Real.pi / 3 < 3 * Real.pi / 2
  constructor <;> linarith [Real.pi_pos]

end
end BryantBlueprint.SphericalEnd
