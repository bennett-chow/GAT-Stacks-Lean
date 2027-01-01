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
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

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

/-! # Measuring a ball when one direction is periodic

An open ball in the flat Euclidean plane times a circle has disk cross-sections.
The circle carries arclength, so its total measure is its period.
-/

noncomputable section

open Set WithLp MeasureTheory
open scoped ENNReal Real

namespace Metric.CircleProduct

variable {ℓ : ℝ}

/-- The disk cut out in the horizontal plane at a fixed vertical coordinate. -/
theorem flat_ball_slice (p : CircleProduct (EuclideanSpace ℝ (Fin 2)) ℓ) {b : ℝ}
    (hb : 0 ≤ b) (z : AddCircle ℓ) :
    (fun x => toLp 2 (x, z)) ⁻¹' ball p b =
      ball p.fst (√(b ^ 2 - dist z p.snd ^ 2)) := by
  ext x
  change dist (toLp 2 (x, z)) p < b ↔ dist x p.fst < _
  rw [prod_dist_eq_of_L2, Real.sqrt_lt (by positivity) hb, Real.lt_sqrt dist_nonneg]
  change dist x p.fst ^ 2 + dist z p.snd ^ 2 < b ^ 2 ↔ _
  constructor <;> intro h <;> linarith

private theorem flat_disk_measure (x : EuclideanSpace ℝ (Fin 2)) (v : ℝ) :
    volume (ball x (√v)) = ENNReal.ofReal (Real.pi * v) := by
  rw [EuclideanSpace.volume_ball_fin_two]
  by_cases hv : 0 ≤ v
  · rw [mul_comm, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hv,
      ← ENNReal.ofReal_mul Real.pi_pos.le]
  · have hv' := le_of_not_ge hv
    have harea := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hv'
    simp [Real.sqrt_eq_zero_of_nonpos hv', ENNReal.ofReal_of_nonpos harea]

variable [hℓ : Fact (0 < ℓ)]

/-- Fubini's theorem for an actual metric ball with any center, lifted to one circle period. -/
theorem flat_ball_measure_integral (p : CircleProduct (EuclideanSpace ℝ (Fin 2)) ℓ)
    {b : ℝ} (hb : 0 ≤ b) :
    measure volume ℓ (ball p b) =
      ∫⁻ z in Ioc (-(ℓ / 2)) (ℓ / 2), ENNReal.ofReal (Real.pi * (b ^ 2 - z ^ 2)) := by
  rw [measure, Measure.map_apply (MeasurableEquiv.toLp 2 _).measurable measurableSet_ball,
    Measure.prod_apply_symm ((MeasurableEquiv.toLp 2 _).measurable measurableSet_ball)]
  calc
    _ = ∫⁻ z : AddCircle ℓ, ENNReal.ofReal (Real.pi * (b ^ 2 - ‖z - p.snd‖ ^ 2)) := by
      apply lintegral_congr
      intro z
      change volume ((fun x => toLp 2 (x, z)) ⁻¹' ball p b) = _
      rw [flat_ball_slice p hb, flat_disk_measure, dist_eq_norm]
    _ = ∫⁻ z : AddCircle ℓ, ENNReal.ofReal (Real.pi * (b ^ 2 - ‖z‖ ^ 2)) :=
      lintegral_sub_right_eq_self
        (fun z : AddCircle ℓ => ENNReal.ofReal (Real.pi * (b ^ 2 - ‖z‖ ^ 2))) _
    _ = _ := by
      rw [← AddCircle.lintegral_preimage ℓ (-(ℓ / 2)), show -(ℓ / 2) + ℓ = ℓ / 2 by ring]
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro z hz
      have hzabs : |z| ≤ |ℓ|/2 := by
        rw [abs_of_pos hℓ.out, abs_le]
        exact ⟨hz.1.le, hz.2⟩
      dsimp only
      rw [(AddCircle.norm_coe_eq_abs_iff ℓ hℓ.out.ne').mpr hzabs, sq_abs]

private theorem integrate_flat_disk_areas {L b : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b) :
    ∫⁻ z in Ioc (-L) L, ENNReal.ofReal (π * (b ^ 2 - z ^ 2)) =
      ENNReal.ofReal (2 * π * (b ^ 2 * min b L - (min b L) ^ 3 / 3)) := by
  let a := min b L
  have ha : 0 ≤ a := le_min hb hL
  have hab : a ≤ b := min_le_left _ _
  have haL : a ≤ L := min_le_right _ _
  let f := fun z : ℝ => π * (b ^ 2 - z ^ 2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hfg : ∀ z ∈ Ioc (-a) a, 0 ≤ f z := by
    intro z hz
    apply mul_nonneg Real.pi_pos.le
    exact sub_nonneg.mpr (sq_le_sq' (by linarith [hz.1]) (hz.2.trans hab))
  have hzero (z : ℝ) (hz : z ∈ Ioc (-L) L) (hz' : z ∉ Ioc (-a) a) : f z ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
    apply sub_nonpos.mpr
    by_cases h : b ≤ L
    · have haeq : a = b := min_eq_left h
      rw [haeq, mem_Ioc, not_and_or, not_lt, not_le] at hz'
      rcases hz' with left | right
      · have hneg : b ≤ -z := by linarith
        nlinarith [mul_self_le_mul_self hb hneg]
      · exact (sq_le_sq₀ hb (hb.trans right.le)).2 right.le
    · have haeq : a = L := min_eq_right (le_of_not_ge h)
      exact (hz' (haeq ▸ hz)).elim
  have hsub : Ioc (-a) a ⊆ Ioc (-L) L := Ioc_subset_Ioc (neg_le_neg haL) haL
  calc
    _ = ∫⁻ z in Ioc (-L) L, (Ioc (-a) a).indicator (fun v => ENNReal.ofReal (f v)) z := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro z hz
      dsimp only
      by_cases h : z ∈ Ioc (-a) a
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        exact ENNReal.ofReal_of_nonpos (hzero z hz h)
    _ = ∫⁻ z in Ioc (-a) a, ENNReal.ofReal (f z) := by
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr hsub]
    _ = ENNReal.ofReal (∫ z in (-a)..a, f z) := by
      rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
      symm
      apply ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hfg)
    _ = _ := by
      congr 1
      dsimp only [f]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (f := fun _ : ℝ => b ^ 2) (g := fun x : ℝ => x ^ 2)
          intervalIntegrable_const
          ((by fun_prop : Continuous fun x : ℝ => x ^ 2).intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_pow]
      change π * ((a - -a) * b ^ 2 - (a ^ (2 + 1) - (-a) ^ (2 + 1)) / (2 + 1)) = _
      dsimp [a]
      ring

/-- Exact volume of the open ball at any horizontal and vertical center. -/
theorem flat_ball_volume (p : CircleProduct (EuclideanSpace ℝ (Fin 2)) ℓ)
    {b : ℝ} (hb : 0 ≤ b) :
    measure volume ℓ (ball p b) =
      ENNReal.ofReal (2 * π * (b ^ 2 * min b (ℓ / 2) - (min b (ℓ / 2)) ^ 3 / 3)) := by
  rw [flat_ball_measure_integral p hb]
  exact integrate_flat_disk_areas (by linarith [hℓ.out]) hb

/-- Balls smaller than the fiber injectivity radius have the Euclidean three-ball volume. -/
theorem flat_ball_volume_before_wrap (p : CircleProduct (EuclideanSpace ℝ (Fin 2)) ℓ)
    {b : ℝ} (hb : 0 ≤ b) (hsmall : b ≤ ℓ / 2) :
    measure volume ℓ (ball p b) = ENNReal.ofReal (4 * π * b ^ 3 / 3) := by
  rw [flat_ball_volume p hb, min_eq_left hsmall]
  congr 1
  ring

/-- Beyond the fiber injectivity radius, the cubic correction is constant. -/
theorem flat_ball_volume_after_wrap (p : CircleProduct (EuclideanSpace ℝ (Fin 2)) ℓ)
    {b : ℝ} (hlarge : ℓ / 2 ≤ b) :
    measure volume ℓ (ball p b) = ENNReal.ofReal (π * ℓ * b ^ 2 - π * ℓ ^ 3 / 12) := by
  rw [flat_ball_volume p (by linarith [hℓ.out]), min_eq_right hlarge]
  congr 1
  ring

/-- At threshold 11π/12 the ball first detects its periodic direction at exactly
one circumference. The inequality holds at every larger radius as well. -/
theorem flat_ball_detection_iff (p : CircleProduct (EuclideanSpace ℝ (Fin 2)) ℓ)
    {b : ℝ} (hb : 0 < b) :
    measure volume ℓ (ball p b) ≤ ENNReal.ofReal ((11 * π / 12) * b ^ 3) ↔ ℓ ≤ b := by
  have hπ := Real.pi_pos
  have hℓpos := hℓ.out
  have hthreshold : 0 ≤ (11 * π / 12) * b ^ 3 := by positivity
  by_cases hs : b ≤ ℓ / 2
  · rw [flat_ball_volume_before_wrap p hb.le hs, ENNReal.ofReal_le_ofReal_iff hthreshold]
    have hgt : (11 * π / 12) * b ^ 3 < 4 * π * b ^ 3 / 3 := by
      nlinarith [mul_pos hπ (pow_pos hb 3)]
    exact iff_of_false hgt.not_ge (by linarith)
  · have htwo : ℓ ≤ 2 * b := by linarith
    rw [flat_ball_volume_after_wrap p (le_of_not_ge hs), ENNReal.ofReal_le_ofReal_iff hthreshold]
    have hquad : 0 < 11 * b ^ 2 - ℓ * b - ℓ ^ 2 := by
      have hsq := (sq_le_sq₀ hℓpos.le (by positivity : 0 ≤ 2 * b)).mpr htwo
      nlinarith [mul_le_mul_of_nonneg_right htwo hb.le, sq_pos_of_pos hb]
    have hfactor : π * ℓ * b ^ 2 - π * ℓ ^ 3 / 12 - (11 * π / 12) * b ^ 3 =
        (ℓ - b) * (π / 12 * (11 * b ^ 2 - ℓ * b - ℓ ^ 2)) := by ring
    have hpos : 0 < π / 12 * (11 * b ^ 2 - ℓ * b - ℓ ^ 2) := mul_pos (by positivity) hquad
    constructor
    · intro h
      by_contra! hlt
      linarith [mul_pos (sub_pos.mpr hlt) hpos]
    · intro h
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hpos.le]

/-- The least positive radius at which the threshold is reached, for every center. -/
theorem first_flat_volume_radius (p : CircleProduct (EuclideanSpace ℝ (Fin 2)) ℓ) :
    IsLeast {b : ℝ | 0 < b ∧
      measure volume ℓ (ball p b) ≤ ENNReal.ofReal ((11 * π / 12) * b ^ 3)} ℓ := by
  refine ⟨⟨hℓ.out, (flat_ball_detection_iff p hℓ.out).mpr le_rfl⟩, ?_⟩
  rintro b ⟨hb, hmeas⟩
  exact (flat_ball_detection_iff p hb).mp hmeas

end Metric.CircleProduct
