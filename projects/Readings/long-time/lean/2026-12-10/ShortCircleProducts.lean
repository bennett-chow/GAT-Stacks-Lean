/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Metric and volume collapse of short circle products

The circle of circumference `ℓ > 0` is the metric quotient `AddCircle ℓ`.
We give its product with a metric base the Euclidean product distance. Projection
has distortion at most `ℓ / 2`; antipodal points of a single fiber realize this.
A product ball of radius `r` projects into the radius-`r` ball in the base.

For the rescaled hyperbolic-plane model in Figure 1.8, one unit of distance
is one base curvature radius. The circle parameter is thus the dimensionless
circumference in these units. All measure bounds use circle arclength.
-/

noncomputable section

open Filter Set WithLp MeasureTheory GromovHausdorff
open scoped NNReal ENNReal UpperHalfPlane MatrixGroups Pointwise Topology

namespace Metric

/-- The Euclidean metric product of the base and the quotient circle of period `ℓ`. -/
abbrev CircleProduct (X : Type*) (ℓ : ℝ) := WithLp 2 (X × AddCircle ℓ)

namespace CircleProduct

variable {X : Type*} {ℓ : ℝ}

section Metric

variable [MetricSpace X]

private theorem product_dist (p q : CircleProduct X ℓ) :
    dist p q = √(dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow] using
    (prod_dist_eq_add (by norm_num : 0 < (2 : ℝ≥0∞).toReal) p q)

/-- Forgetting the circle coordinate changes distances by at most half a circumference. -/
theorem projection_distortion (hℓ : 0 < ℓ) (p q : CircleProduct X ℓ) :
    |dist p q - dist p.fst q.fst| ≤ ℓ / 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (dist_fst_le p q)), sub_le_iff_le_add', product_dist]
  have hf : dist p.snd q.snd ≤ ℓ / 2 := by
    simpa only [dist_eq_norm, abs_of_pos hℓ] using
      (AddCircle.norm_le_half_period ℓ (x := p.snd - q.snd) hℓ.ne')
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [sq_le_sq₀ (dist_nonneg (x := p.snd) (y := q.snd)) (by positivity : 0 ≤ ℓ / 2)
    |>.mpr hf, mul_nonneg (dist_nonneg (x := p.fst) (y := q.fst)) hℓ.le]

/-- On each fiber, a point and its antipode realize the distortion bound. -/
theorem dist_fiber_antipodes (hℓ : 0 < ℓ) (x : X) :
    dist (toLp 2 (x, (↑(ℓ / 2) : AddCircle ℓ))) (toLp 2 (x, (0 : AddCircle ℓ))) =
      ℓ / 2 := by
  rw [product_dist]
  simp [AddCircle.norm_half_period_eq, abs_of_pos hℓ, Real.sqrt_sq (half_pos hℓ).le]

-- These local instances package closed balls as nonempty compact spaces for Mathlib's
-- Gromov–Hausdorff distance. They place no extra assumptions on the ambient product.
local instance [Fact (0 < ℓ)] [ProperSpace X] : ProperSpace (CircleProduct X ℓ) :=
  (prod_antilipschitzWith_toLp 2 X (AddCircle ℓ)).properSpace
    (prod_continuous_toLp ..) (toLp_surjective 2)

local instance {Y : Type*} [PseudoMetricSpace Y] (y : Y) (R : ℝ≥0) :
    Nonempty (closedBall y (R : ℝ)) := ⟨⟨y, mem_closedBall_self R.property⟩⟩

/-- Project a whole closed ball onto the ball of the same radius in the base.
Every point lifts at the central circle coordinate, including points on the sphere. -/
theorem projection_closedBall (p : CircleProduct X ℓ) (R : ℝ) :
    WithLp.fst '' closedBall p R = closedBall p.fst R := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (dist_fst_le q p).trans hq
  · intro hx
    refine ⟨toLp 2 (x, p.snd), ?_, rfl⟩
    simpa [mem_closedBall, product_dist, Real.sqrt_sq dist_nonneg] using hx

/-- Compact balls of every radius approach the corresponding base balls with error at most
one quarter of the circumference. In particular the base itself may be noncompact. -/
theorem ghDist_closedBall_le [hℓ : Fact (0 < ℓ)] [ProperSpace X]
    (p : CircleProduct X ℓ) (R : ℝ≥0) :
    ghDist (closedBall p (R : ℝ)) (closedBall p.fst (R : ℝ)) ≤ ℓ / 4 := by
  let π (q : closedBall p (R : ℝ)) : closedBall p.fst (R : ℝ) :=
    ⟨q.val.fst, (dist_fst_le q.val p).trans q.property⟩
  have onto : Function.Surjective π := by
    rintro ⟨x, hx⟩
    rw [← projection_closedBall p R] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨⟨q, hq⟩, rfl⟩
  have h := ghDist_le_of_approx_subsets (s := (univ : Set (closedBall p (R : ℝ))))
    (fun q => π q.val) (ε₁ := 0) (ε₂ := ℓ / 2) (ε₃ := 0)
    (fun q => ⟨q, mem_univ q, by simp⟩)
    (fun x => by obtain ⟨q, rfl⟩ := onto x; exact ⟨⟨q, mem_univ q⟩, by simp⟩)
    (fun u v => projection_distortion hℓ.out u.val.val v.val.val)
  linarith

/-- As circle circumferences tend to zero, the compact Gromov–Hausdorff distances
of corresponding closed balls tend to zero, for any fixed radius and any choice of centers. -/
theorem ghDist_closedBall_tendsto_zero [ProperSpace X] {ι : Type*} {L : Filter ι}
    (ε : ι → ℝ) [∀ i, Fact (0 < ε i)] (p : (i : ι) → CircleProduct X (ε i))
    (R : ℝ≥0) (hε : Tendsto ε L (𝓝 0)) :
    Tendsto (fun i => ghDist (closedBall (p i) (R : ℝ)) (closedBall (p i).fst (R : ℝ)))
      L (𝓝 0) := by
  apply squeeze_zero (fun _ => dist_nonneg) (fun i => ghDist_closedBall_le (p i) R)
  simpa only [zero_div] using hε.div_const 4

end Metric

section Volume

variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Fact (0 < ℓ)]

/-- Product of a base measure and circle arclength, in Euclidean product coordinates. -/
def measure (μ : Measure X) (ℓ : ℝ) [Fact (0 < ℓ)] : Measure (CircleProduct X ℓ) :=
  (μ.prod volume).map (MeasurableEquiv.toLp 2 (X × AddCircle ℓ))

/-- Project a metric ball to the base and bound it by the entire circle above that disk. -/
theorem measure_ball_le (μ : Measure X) (p : CircleProduct X ℓ) (r : ℝ) :
    measure μ ℓ (ball p r) ≤ μ (ball p.fst r) * ENNReal.ofReal ℓ := by
  rw [measure, Measure.map_apply (MeasurableEquiv.toLp 2 _).measurable measurableSet_ball]
  calc
    _ ≤ (μ.prod volume) (ball p.fst r ×ˢ (univ : Set (AddCircle ℓ))) := by
      apply measure_mono
      intro q hq
      exact ⟨(dist_fst_le (toLp 2 q) p).trans_lt hq, mem_univ _⟩
    _ = _ := by rw [Measure.prod_prod, AddCircle.measure_univ]

/-- A two-dimensional area estimate in the base gives the dimensionless three-dimensional
estimate in the product. The area hypothesis is in extended measure, so it includes finiteness. -/
theorem normalized_ball_volume_le (μ : Measure X) (p : CircleProduct X ℓ) {r : ℝ}
    (hr : 0 < r) (C : ℝ≥0) (harea : μ (ball p.fst r) ≤ ENNReal.ofReal (C * r ^ 2)) :
    (measure μ ℓ).real (ball p r) / r ^ 3 ≤ C * (ℓ / r) := by
  have h := (measure_ball_le μ p r).trans (mul_le_mul_left harea _)
  have hrhs : 0 ≤ (C : ℝ) * r ^ 2 := by positivity
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hrhs, ENNReal.toReal_ofReal (Fact.out : 0 < ℓ).le]
    at h'
  rw [div_le_iff₀ (pow_pos hr 3)]
  calc
    _ ≤ C * r ^ 2 * ℓ := h'
    _ = _ := by field_simp

end Volume

private theorem upperHalfPlane_volume_ball_eq (z w : ℍ) (r : ℝ) :
    volume (ball z r) = volume (ball w r) := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) w z
  rw [← hg, ← smul_ball]
  exact measure_smul volume (g : GL (Fin 2) ℝ) (ball w r)

/-- The three-dimensional unit-ball volume is at most the area of one fixed hyperbolic
unit disk times the circumference, uniformly in the center. -/
theorem hyperbolic_unitBall_volume_le [hℓ : Fact (0 < ℓ)] (p : CircleProduct ℍ ℓ) :
    (measure volume ℓ).real (ball p 1) ≤ volume.real (ball UpperHalfPlane.I 1) * ℓ := by
  have h := measure_ball_le volume p 1
  rw [upperHalfPlane_volume_ball_eq p.fst UpperHalfPlane.I] at h
  have hf : volume (ball UpperHalfPlane.I 1) ≠ ∞ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall UpperHalfPlane.I 1).measure_lt_top |>.ne
  simpa only [Measure.real_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hℓ.out.le] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top) h

/-- Vanishing relative circumference forces unit-ball volumes to vanish even for moving centers. -/
theorem hyperbolic_unitBall_volume_tendsto_zero {ι : Type*} {L : Filter ι} (ε : ι → ℝ)
    [∀ i, Fact (0 < ε i)] (p : (i : ι) → CircleProduct ℍ (ε i))
    (hε : Tendsto ε L (𝓝 0)) :
    Tendsto (fun i => (measure volume (ε i)).real (ball (p i) 1)) L (𝓝 0) := by
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun i => hyperbolic_unitBall_volume_le (p i))
  simpa only [mul_zero] using hε.const_mul (volume.real (ball UpperHalfPlane.I 1))

/-- Circumference in curvature units for the product of a plane of initial curvature
`−1` evolving by `h(t) = (1 + 2t) h(0)` and a circle of fixed circumference `ℓ`. -/
def relativeCircumference (ℓ : ℝ) (t : ℝ≥0) : ℝ := ℓ / √(1 + 2 * (t : ℝ))

theorem relativeCircumference_tendsto_zero (ℓ : ℝ) :
    Tendsto (relativeCircumference ℓ) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hbase : Tendsto (fun t : ℝ≥0 => 1 + 2 * (t : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun t => by
      change (t : ℝ) ≤ 1 + 2 * (t : ℝ)
      linarith only [show 0 ≤ (t : ℝ) from t.property]) ht
  have h := Real.tendsto_sqrt_atTop.comp hbase
  unfold relativeCircumference
  simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_zero.comp h).const_mul ℓ

/-- The last frame of Figure 1.8, evaluated at model time `143 / 2`. -/
example : relativeCircumference (1 / 2) (143 / 2) = 1 / 24 := by
  have hs : √(144 : ℝ) = 12 := by
    rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [relativeCircumference, hs]

local instance [hℓ : Fact (0 < ℓ)] (t : ℝ≥0) : Fact (0 < relativeCircumference ℓ t) :=
  ⟨div_pos hℓ.out (Real.sqrt_pos.mpr (by positivity))⟩

/-- In the expanding product model, the volume of a curvature-normalized unit ball tends
to zero as flow time tends to infinity, for arbitrary moving centers. -/
theorem expandingPlane_circle_volume_tendsto_zero [Fact (0 < ℓ)]
    (p : (t : ℝ≥0) → CircleProduct ℍ (relativeCircumference ℓ t)) :
    Tendsto (fun t => (measure volume (relativeCircumference ℓ t)).real (ball (p t) 1))
      atTop (𝓝 0) := by
  exact hyperbolic_unitBall_volume_tendsto_zero _ p (relativeCircumference_tendsto_zero ℓ)

end CircleProduct

end Metric
