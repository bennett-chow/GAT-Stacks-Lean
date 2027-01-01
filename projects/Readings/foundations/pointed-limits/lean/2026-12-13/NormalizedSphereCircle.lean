/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.Sphere.ConstCurvature
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Curvature.ScalarSectional
import DifferentialGeometry.Geometry.Curvature.Product

/-! # The volume-normalized flow on the closed product of a sphere and a circle

We differentiate the metric on actual tangent vectors.  The scalar curvature
is spatially constant, so it is also the normalized equation's mean scalar. -/

noncomputable section
set_option autoImplicit false

namespace RicciFlow.NormalizedSphereCircle

open Set Filter Bundle Manifold Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open scoped ContDiff Manifold Topology

abbrev SphereTwo := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev CircleOne := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩

private abbrev g₂ := roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
private abbrev g₁ := roundMetric (E := EuclideanSpace ℝ (Fin 2)) (n := 1)

def remainingFraction (T s : ℝ) : ℝ := 1 - s / (3 * T)

private theorem remaining_pos {T s : ℝ} (hT : 0 < T) (hs : s < 3 * T) :
    0 < remainingFraction T s := by
  apply sub_pos.mpr
  exact (div_lt_one (by positivity)).mpr hs

/-- Before the terminal time these are smooth product metrics on S² × S¹. -/
def normalizedMetric {T a s : ℝ} (hT : 0 < T) (ha : 0 < a) (hs : s < 3 * T) :
    SmoothRiemannianMetric ((𝓡 2).prod (𝓡 1)) (SphereTwo × CircleOne) :=
  let w := remainingFraction T s
  let hw := remaining_pos hT hs
  (scaleMetric (2 * T * w) (by positivity) g₂).prod
    (scaleMetric ((a / w) ^ 2) (sq_pos_of_pos (div_pos ha hw)) g₁)

private theorem twoSphere_scalar (x : SphereTwo) : metricScalarAt g₂ x = 2 := by
  have h := metricScalarAt_of_constant_sectional g₂ x 1 (fun u v => by
    rw [roundMetric_sec_value, one_mul]
    ring)
  rw [h, finrank_euclideanSpace_fin]
  norm_num

/-- The scalar at every point of the actual product tends to infinity at
the finite normalized endpoint; this formula also gives the spatial mean. -/
theorem normalized_scalar {T a s : ℝ} (hT : 0 < T) (ha : 0 < a) (hs : s < 3 * T)
    (x : SphereTwo × CircleOne) :
    metricScalarAt (normalizedMetric hT ha hs) x = 3 / (3 * T - s) := by
  have hden : 3 * T - s ≠ 0 := (sub_pos.mpr hs).ne'
  change metricScalarAt ((scaleMetric _ _ g₂).prod (scaleMetric _ _ g₁)) x = _
  rw [metricScalarAt_productMetric, metricScalarAt_scaleMetric,
    twoSphere_scalar, metricScalarAt_eq_zero_of_finrank_le_one _ (by simp) x.2, add_zero]
  unfold remainingFraction
  field_simp [hT.ne', hden]
-- End of normalized_scalar

/-- On every pair of tangent vectors the displayed metric solves the
volume-normalized Ricci flow equation in dimension three. -/
theorem normalized_metric_equation {T a s : ℝ} (hT : 0 < T) (ha : 0 < a) (hs : s < 3 * T)
    (x : SphereTwo × CircleOne) (X Y : TangentSpace ((𝓡 2).prod (𝓡 1)) x) :
    let g := normalizedMetric hT ha hs
    let A := fun q => 2 * T * remainingFraction T q
    let B := fun q => (a / remainingFraction T q) ^ 2
    let f := fun q => A q * g₂.inner x.1 X.1 Y.1 + B q * g₁.inner x.2 X.2 Y.2
    (∀ q (hq : q < 3 * T), f q = (normalizedMetric hT ha hq).inner x X Y) ∧
      HasDerivAt f
        (-2 * ricciTensor g x X Y + (2 / 3 : ℝ) * metricScalarAt g x * g.inner x X Y) s := by
  dsimp only
  have hpair (q : ℝ) (hq : q < 3 * T) :
      (normalizedMetric hT ha hq).inner x X Y =
        2 * T * remainingFraction T q * g₂.inner x.1 X.1 Y.1 +
          (a / remainingFraction T q) ^ 2 * g₁.inner x.2 X.2 Y.2 := by
    unfold normalizedMetric
    rw [SmoothRiemannianMetric.prod_inner]
    exact congrArg₂ (· + ·) (scaleMetric_inner _ _ g₂ x.1 X.1 Y.1)
      (scaleMetric_inner _ _ g₁ x.2 X.2 Y.2)
  refine ⟨fun q hq => (hpair q hq).symm, ?_⟩
  have hric : ricciTensor (normalizedMetric hT ha hs) x X Y = g₂.inner x.1 X.1 Y.1 := by
    unfold normalizedMetric
    rw [ricciTensor_productMetric]
    calc
      _ = ricciTensor g₂ x.1 X.1 Y.1 + ricciTensor g₁ x.2 X.2 Y.2 :=
        congrArg₂ (· + ·) (ricciTensor_scaleMetric _ _ g₂ x.1 X.1 Y.1)
          (ricciTensor_scaleMetric _ _ g₁ x.2 X.2 Y.2)
      _ = _ := by
        rw [roundMetric_ricciTensor (n := 2) x.1 X.1 Y.1,
          roundMetric_ricciTensor (n := 1) x.2 X.2 Y.2]
        norm_num
  have hw := remaining_pos hT hs
  have hdw : HasDerivAt (remainingFraction T) (0 - 1 / (3 * T)) s :=
    (hasDerivAt_const s 1).sub ((hasDerivAt_id s).div_const (3 * T))
  have hdA := hdw.const_mul (2 * T)
  have hdB := ((hasDerivAt_const s a).div hdw hw.ne').pow 2
  apply ((hdA.mul_const _).add (hdB.mul_const _)).congr_deriv
  rw [normalized_scalar hT ha hs, hpair s hs, hric]
  have hrel : 3 * T - s = 3 * T * remainingFraction T s := by
    unfold remainingFraction
    field_simp
  rw [hrel]
  norm_num only [Pi.div_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp [hT.ne', hw.ne']
  ring
-- End of normalized_metric_equation

/-- The inverse time change has the reciprocal metric scale as its derivative.
It sends the finite normalized endpoint 3T to ordinary extinction time T. -/
theorem finite_clock {T : ℝ} (hT : 0 < T) (s : ℝ) :
    let t := fun q => T * (1 - remainingFraction T q ^ 3)
    HasDerivAt t (remainingFraction T s ^ 2) s ∧ t 0 = 0 ∧ t (3 * T) = T := by
  dsimp only
  have hdw : HasDerivAt (remainingFraction T) (0 - 1 / (3 * T)) s :=
    (hasDerivAt_const s 1).sub ((hasDerivAt_id s).div_const (3 * T))
  refine ⟨(((hasDerivAt_const s 1).sub (hdw.pow 3)).const_mul T).congr_deriv ?_, ?_, ?_⟩
  · field_simp
    ring
  · simp [remainingFraction]
  · simp [remainingFraction, hT.ne']
-- End of finite_clock

/-- The spherical area factor times the circle-length factor is one, even
though the circle length itself can exceed any prescribed positive multiple. -/
theorem constant_volume_unbounded_circle {T : ℝ} (hT : 0 < T) (K : ℝ) (hK : 0 < K) :
    ∃ s ∈ Ico 0 (3 * T),
      remainingFraction T s * (1 / remainingFraction T s) = 1 ∧
        K < 1 / remainingFraction T s := by
  let s := 3 * T * (1 - 1 / (K + 1))
  have hpos : 0 < K + 1 := by linarith
  have hlt : 1 / (K + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
  have hw : remainingFraction T s = 1 / (K + 1) := by
    unfold remainingFraction s
    field_simp
    ring
  refine ⟨s, ⟨mul_nonneg (by positivity) (sub_pos.mpr hlt).le, ?_⟩, ?_, ?_⟩
  · dsimp only [s]
    exact mul_lt_of_lt_one_right (by positivity) (sub_lt_self _ (one_div_pos.mpr hpos))
  · rw [hw]
    field_simp
  · rw [hw, one_div_one_div]
    linarith
-- End of constant_volume_unbounded_circle

end RicciFlow.NormalizedSphereCircle
