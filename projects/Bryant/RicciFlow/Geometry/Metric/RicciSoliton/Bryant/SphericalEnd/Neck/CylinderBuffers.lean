/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.BallCapture
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Metric.Cylinder
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.LevelNeckSweep

/-!
# Metric buffers in a marked round cylinder

Axial projection is distance-decreasing. Conversely any point in a bounded
axial slab is within the sum of its height and the link diameter from the
center. Qin's distance comparison for a partial diffeomorphism transfers
these bounds to the physical metric using quadratic-form bounds only on
one compact slab. In particular the centered ambient ball is captured by
the image even when there could be shorter curves outside the chart.
-/

open Bundle Set Filter Metric Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Metric
noncomputable section
namespace BryantBlueprint.SphericalEnd
local notation "S" => RoundLink
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "I₄" => 𝓘(ℝ, Euc 4)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem line_edist (t : ℝ) :
    riemannianEDistOf (euclideanMetric (E := ℝ)) 0 t = ENNReal.ofReal |t| := by
  change riemannianEDist 𝓘(ℝ, ℝ) 0 t = _
  rw [← IsRiemannianManifold.out, edist_dist, Real.dist_eq, zero_sub, abs_neg]

/-- The intrinsic link diameter is finite in every smooth metric on the compact round link. -/
theorem exists_finite_round_link_distance_bound (h : SmoothRiemannianMetric (𝓡 3) S) :
    ∃ D ≥ 0, ∀ p q, riemannianEDistOf h p q ≤ ENNReal.ofReal D := by
  obtain ⟨o⟩ := (inferInstance : Nonempty S)
  obtain ⟨z, _, hmax⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set S).Nonempty)
    (continuous_riemannianEDist h o).continuousOn
  let R := (riemannianEDistOf h o z).toReal
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  have hub (x : S) : riemannianEDistOf h o x ≤ ENNReal.ofReal R := by
    rw [ENNReal.ofReal_toReal (riemannianEDistOf_ne_top h o z)]
    exact hmax (mem_univ x)
  refine ⟨R + R, add_nonneg hR hR, fun p q => ?_⟩
  rw [ENNReal.ofReal_add hR hR]
  have hsym : riemannianEDistOf h p o = riemannianEDistOf h o p := by
    let : RiemannianBundle (TangentSpace (𝓡 3) : S → Type _) := ⟨h.toRiemannianMetric⟩
    exact riemannianEDist_comm
  exact (riemannianEDistOf_triangle h p o q).trans
    (add_le_add (hsym ▸ hub p) (hub q))

private theorem cylinder_closedBall_subset_slab (h : SmoothRiemannianMetric (𝓡 3) S)
    (q : S) {b : ℝ} (hb : 0 ≤ b) :
    riemannianClosedBallOf (cylinderMetric h) (q,0) b ⊆ univ ×ˢ Icc (-b) b := by
  intro y hy
  have hh := (riemannianEDistOf_snd_le_prod h (euclideanMetric (E := ℝ)) (q,0) y).trans hy
  change riemannianEDistOf (euclideanMetric (E := ℝ)) 0 y.2 ≤ ENNReal.ofReal b at hh
  rw [line_edist, ENNReal.ofReal_le_ofReal_iff hb] at hh
  exact ⟨mem_univ _, abs_le.mp hh⟩

private theorem cylinder_edist_le_of_link_bound (h : SmoothRiemannianMetric (𝓡 3) S)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ p q, riemannianEDistOf h p q ≤ ENNReal.ofReal D)
    (q : S) (y : S × ℝ) :
    riemannianEDistOf (cylinderMetric h) (q,0) y ≤ ENNReal.ofReal (D + |y.2|) := by
  have ht := riemannianEDistOf_triangle (h.prod (euclideanMetric (E := ℝ))) (q,0) (y.1,0) y
  change _ ≤ riemannianEDistOf (h.prod (euclideanMetric (E := ℝ))) (q,0) (y.1,0) +
    riemannianEDistOf (h.prod (euclideanMetric (E := ℝ))) (y.1,0) (y.1,y.2) at ht
  rw [riemannianEDistOf_prod_left, riemannianEDistOf_prod_right, line_edist] at ht
  rw [ENNReal.ofReal_add hD (abs_nonneg _)]
  exact ht.trans (add_le_add_left (hdiam q y.1) _)

/-- In the physical metric used for the pulled-back quadratic forms, the
short slab lies in the center ball, the sixfold ambient ball lies in the
long slab, and the long slab has a bounded ambient observation radius. -/
theorem cylinder_bands_of_quadratic_bounds
    (h : SmoothRiemannianMetric (𝓡 3) S) (G : SmoothRiemannianMetric I₄ M)
    (F : PartialDiffeomorph P I₄ (S × ℝ) M ∞) (q : S) {D s r b A : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ p z, riemannianEDistOf h p z ≤ ENNReal.ofReal D)
    (hs : 0 < s) (hshort : 2 * (D + s) < r) (hbig : 12 * r < b) (hfar : D + b < A)
    (hsrc : univ ×ˢ Icc (-A) A ⊆ F.source)
    (hupper : ∀ x ∈ univ ×ˢ Icc (-A) A, ∀ v : TangentSpace P x,
      let w := mfderiv P I₄ F x v
      G.inner (F x) w w ≤ 2 ^ 2 * (cylinderMetric h).inner x v v)
    (hlower : ∀ x ∈ univ ×ˢ Icc (-A) A, ∀ v : TangentSpace P x,
      let w := mfderiv P I₄ F x v
      (cylinderMetric h).inner x v v ≤ 2 ^ 2 * G.inner (F x) w w) :
    (F '' (univ ×ˢ Icc (-s) s) ⊆ riemannianBallOf G (F (q,0)) r) ∧
    (riemannianBallOf G (F (q,0)) (6*r) ⊆ F '' (univ ×ˢ Ioo (-b) b)) ∧
    (F '' (univ ×ˢ Ioo (-b) b) ⊆ riemannianBallOf G (F (q,0)) (2*A)) := by
  let K := cylinderMetric h
  let z := (q,(0 : ℝ))
  have hr : 0 < r := by linarith
  have hb : 0 < b := by linarith
  have hA : 0 < A := by linarith
  have hKU := cylinder_closedBall_subset_slab h q hA.le
  have hforward (y : S × ℝ) (hy : |y.2| ≤ b) :
      riemannianEDistOf G (F z) (F y) ≤ ENNReal.ofReal (2 * (D + |y.2|)) := by
    have hdist := cylinder_edist_le_of_link_bound h hD hdiam q y
    have hdist' : riemannianEDistOf K z y < ENNReal.ofReal A :=
      hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hA).mpr (by linarith))
    have hh := edistOf_map_le_of_metric_upper_on_ball K G F z y hA (by norm_num : (0 : ℝ) < 2)
      (hKU.trans hsrc) (fun x hx => hupper x (hKU hx)) hdist'
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact hh.trans (mul_le_mul_of_nonneg_left hdist zero_le)
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    apply (hforward y (le_trans (abs_le.mpr hy.2) (by linarith))).trans_lt
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
      (by linarith [abs_le.mpr hy.2])
  constructor
  · let K₀ := riemannianClosedBallOf K z (12*r)
    have hK₀ := cylinder_closedBall_subset_slab h q (show 0 ≤ 12*r by positivity)
    have hA' : K₀ ⊆ univ ×ˢ Icc (-A) A := fun y hy => ⟨mem_univ _, by
      have := (hK₀ hy).2
      exact ⟨by linarith [this.1], by linarith [this.2]⟩⟩
    have hcompact : IsCompact K₀ := (isCompact_univ.prod isCompact_Icc).of_isClosed_subset
      (isClosed_le (continuous_riemannianEDist K z) continuous_const) hK₀
    have hh := PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower K G F z
      (show 0 < 12*r by positivity) (by norm_num : (0 : ℝ) < 2) hcompact (hA'.trans hsrc)
      (fun x hx => hlower x (hA' hx))
    rw [show 12*r / 2 = 6*r by ring] at hh
    exact hh.trans (image_mono (fun y hy => ⟨mem_univ _, by
      have := (hK₀ hy).2
      exact ⟨by linarith [this.1], by linarith [this.2]⟩⟩))
  · rintro _ ⟨y, hy, rfl⟩
    have h := abs_lt.mpr hy.2
    apply (hforward y h.le).trans_lt
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr (by linarith)

end BryantBlueprint.SphericalEnd
