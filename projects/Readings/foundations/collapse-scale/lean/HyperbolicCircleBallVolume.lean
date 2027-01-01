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
import Mathlib.Topology.Order.IsLUB
import Mathlib.MeasureTheory.Integral.DominatedConvergence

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

end

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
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

end

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
/-! # Area of a metric disk in the upper half-plane

The Cayley transform identifies a hyperbolic ball about `I` with a Euclidean disk.
It converts the upper half-plane area element into a radial density.
-/

noncomputable section

open Metric Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Real Topology Pointwise

namespace UpperHalfPlane

private def cayley (z : ℂ) : ℂ := Complex.I * (1 + z) / (1 - z)

private def diskCoordinate (w : ℂ) : ℂ := (w - Complex.I) / (w + Complex.I)

private theorem denominator_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  simp [← sub_eq_zero.mp h] at hz

private theorem upper_denominator_ne_zero (w : ℍ) : (w : ℂ) + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith [w.im_pos]

private theorem diskCoordinate_cayley {z : ℂ} (hz : ‖z‖ < 1) : diskCoordinate (cayley z) = z := by
  have h := denominator_ne_zero hz
  have hnum : Complex.I * (1 + z) / (1-z) + Complex.I = 2 * Complex.I / (1 - z) := by
    field_simp
    ring
  rw [diskCoordinate, cayley, hnum]
  field_simp
  ring

private theorem cayley_diskCoordinate (w : ℍ) : cayley (diskCoordinate w) = w := by
  have hw := upper_denominator_ne_zero w
  have hnum : 1 - ((w : ℂ) - Complex.I) / (w + Complex.I) = 2 * Complex.I / (w + Complex.I) := by
    field_simp
    ring
  rw [cayley, diskCoordinate, hnum]
  field_simp
  ring

private theorem cayley_im (z : ℂ) :
    (cayley z).im = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  rw [cayley, Complex.div_im, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.mul_im, Complex.mul_re]
  ring

private theorem coordinate_norm_sq (w : ℍ) :
    ‖diskCoordinate w‖ ^ 2 = (Real.cosh (dist w I) - 1) / (Real.cosh (dist w I) + 1) := by
  have hden : Complex.normSq ((w : ℂ) + Complex.I) ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (upper_denominator_ne_zero w))
  rw [diskCoordinate, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    div_eq_div_iff hden (by positivity), cosh_dist']
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, add_zero, sub_zero, coe_re, coe_im, I_re, I_im]
  field_simp [w.im_ne_zero]
  ring

private def diskRadius (r : ℝ) : ℝ := √((Real.cosh r - 1) / (Real.cosh r + 1))

private theorem diskRadius_nonneg (r : ℝ) : 0 ≤ diskRadius r := Real.sqrt_nonneg _

private theorem diskRadius_sq (r : ℝ) :
    diskRadius r ^ 2 = (Real.cosh r - 1) / (Real.cosh r + 1) :=
  Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (Real.one_le_cosh r)) (by positivity))

private theorem diskRadius_lt_one (r : ℝ) : diskRadius r < 1 := by
  have h : diskRadius r ^ 2 < 1 := by
    rw [diskRadius_sq, div_lt_one (by positivity)]
    linarith
  nlinarith [sq_nonneg (diskRadius r - 1)]

private theorem norm_diskCoordinate_lt (w : ℍ) {r : ℝ} (hr : 0 ≤ r) :
    ‖diskCoordinate w‖ < diskRadius r ↔ dist w I < r := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (diskRadius_nonneg _), coordinate_norm_sq, diskRadius_sq,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have hc : Real.cosh (dist w I) < Real.cosh r ↔ dist w I < r := by
    rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg hr]
  rw [← hc]
  constructor <;> intro h <;> nlinarith

private theorem cayley_image_disk {r : ℝ} (hr : 0 ≤ r) :
    cayley '' ball 0 (diskRadius r) = ((↑) : ℍ → ℂ) '' ball I r := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : ‖z‖ < diskRadius r := by simpa using hz
    have hunit := hz'.trans (diskRadius_lt_one r)
    have hy : 0 < (cayley z).im := by
      rw [cayley_im]
      refine div_pos (sub_pos.mpr ?_)
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (denominator_ne_zero hunit)))
      simpa using pow_lt_pow_left₀ hunit (norm_nonneg _) (by norm_num : 2 ≠ 0)
    refine ⟨⟨cayley z, hy⟩, (norm_diskCoordinate_lt _ hr).mp ?_, rfl⟩
    simpa only [diskCoordinate_cayley hunit] using hz'
  · rintro ⟨y, hy, rfl⟩
    exact ⟨diskCoordinate y, by simpa using (norm_diskCoordinate_lt y hr).mpr hy,
      cayley_diskCoordinate y⟩

private def cayleyDerivative (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ (2 * Complex.I / (1 - z) ^ 2)).restrictScalars ℝ

private theorem hasFDerivAt_cayley {z : ℂ} (hz : ‖z‖ < 1) :
    HasFDerivAt cayley (cayleyDerivative z) z := by
  have h : HasDerivAt cayley (2 * Complex.I / (1 - z) ^ 2) z := by
    have hd := (((hasDerivAt_id z).const_add 1).const_mul Complex.I).div
      ((hasDerivAt_id z).const_sub 1) (denominator_ne_zero hz)
    convert hd using 1
    · rfl
    · simp only [id_eq]; ring
  exact h.hasFDerivAt.restrictScalars ℝ

private theorem det_cayleyDerivative (z : ℂ) :
    (cayleyDerivative z).det = 4 / ‖1 - z‖ ^ 4 := by
  simp [cayleyDerivative, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq, norm_pow]
  ring

private theorem transformed_area_density {z : ℂ} (hz : ‖z‖ < 1) :
    ENNReal.ofReal |(cayleyDerivative z).det| *
      ↑((1 / ‖(cayley z).im‖₊) ^ 2 : ℝ≥0) =
      ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2) := by
  have hn := norm_pos_iff.mpr (denominator_ne_zero hz)
  have hs : 0 < 1 - ‖z‖ ^ 2 := by
    nlinarith [sq_lt_sq₀ (norm_nonneg z) (by norm_num : 0 ≤ (1 : ℝ)) |>.mpr hz]
  have hi : 0 < (cayley z).im := by rw [cayley_im]; positivity
  rw [det_cayleyDerivative, abs_of_nonneg (by positivity)]
  have hco : (↑((1 / ‖(cayley z).im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal ((1 / (cayley z).im) ^ 2) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    push_cast
    rw [Real.norm_of_nonneg hi.le]
  rw [hco, ← ENNReal.ofReal_mul (by positivity), cayley_im]
  congr 1
  field_simp

private theorem area_at_mark_integral {r : ℝ} (hr : 0 ≤ r) :
    volume (ball I r) = ∫⁻ z : ℂ in ball 0 (diskRadius r),
      ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2) := by
  have hnorm {z : ℂ} (hz : z ∈ ball 0 (diskRadius r)) : ‖z‖ < 1 :=
    (show ‖z‖ < diskRadius r by simpa using hz).trans (diskRadius_lt_one r)
  have hinj : InjOn cayley (ball 0 (diskRadius r)) := by
    intro z hz w hw h
    simpa only [diskCoordinate_cayley (hnorm hz), diskCoordinate_cayley (hnorm hw)] using
      congrArg diskCoordinate h
  rw [volume_eq_lintegral, ← cayley_image_disk hr,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball
      (f' := cayleyDerivative) (fun _ hz => (hasFDerivAt_cayley (hnorm hz)).hasFDerivWithinAt)
      hinj]
  exact setLIntegral_congr_fun measurableSet_ball fun _ hz => transformed_area_density (hnorm hz)

private theorem radial_disk_integral {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    ∫⁻ z : ℂ in ball 0 q, ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2) =
      ENNReal.ofReal (4 * π * q ^ 2 / (1 - q ^ 2)) := by
  let f : ℝ → ℝ := fun u => 4 / (1 - u ^ 2) ^ 2
  have hden {u : ℝ} (hu : |u| ≤ q) : 0 < 1 - u ^ 2 := by
    nlinarith [sq_lt_one_iff_abs_lt_one u |>.mpr (hu.trans_lt hq1)]
  have hcont : ContinuousOn (fun z : ℂ => f ‖z‖) (closedBall 0 q) := by
    apply continuousOn_const.div
    · fun_prop
    · intro z hz
      exact pow_ne_zero _ (hden (by simpa using hz)).ne'
  have hmass : IntegrableOn (fun z : ℂ => f ‖z‖) (ball 0 q) :=
    (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hnn : 0 ≤ᵐ[volume.restrict (ball (0 : ℂ) q)] fun z : ℂ => f ‖z‖ :=
    ae_of_all _ fun _ => by dsimp [f]; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hmass hnn]
  congr 1
  have hin : (ball (0 : ℂ) q).indicator (fun z => f ‖z‖) =
      fun z : ℂ => (Iio q).indicator f ‖z‖ := by
    ext z
    by_cases h : ‖z‖ < q <;> simp [h, Set.indicator, mem_ball]
  rw [← integral_indicator measurableSet_ball, hin, integral_fun_norm_addHaar]
  have hball : volume.real (ball (0 : ℂ) 1) = π := by simp [Measure.real_def, Complex.volume_ball]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, hball, nsmul_eq_mul,
    smul_eq_mul]
  have hi : (∫ y in Ioi (0 : ℝ), y * (Iio q).indicator f y) = ∫ y in (0 : ℝ)..q, y * f y := by
    rw [intervalIntegral.integral_of_le hq, integral_Ioc_eq_integral_Ioo]
    have hs : Ioo 0 q = Iio q ∩ Ioi 0 := by ext y; simp [and_comm]
    rw [hs, ← Measure.restrict_restrict measurableSet_Iio, ← integral_indicator measurableSet_Iio]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    by_cases h : x ∈ Iio q <;> simp [h]
  rw [hi]
  have hcf : ContinuousOn (fun y => y * f y) (Icc 0 q) := by
    apply continuousOn_id.mul
    apply continuousOn_const.div
    · fun_prop
    · intro y hy
      exact pow_ne_zero _ (hden (by rw [abs_of_nonneg hy.1]; exact hy.2)).ne'
  have hanti : (∫ y in (0 : ℝ)..q, y * f y) = 2 / (1 - q ^ 2) - 2 := by
    conv_rhs => rhs; rw [← show 2 / (1 - (0 : ℝ) ^ 2) = 2 by norm_num]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => 2 / (1 - y ^ 2))
    · intro x hx
      rw [uIcc_of_le hq] at hx
      have hn := (hden (by rw [abs_of_nonneg hx.1]; exact hx.2)).ne'
      have hd := (hasDerivAt_const x (2 : ℝ)).div (((hasDerivAt_id x).pow 2).const_sub 1) hn
      convert hd using 1
      · rfl
      · dsimp [f]; ring
    · exact hcf.intervalIntegrable_of_Icc hq
  rw [hanti]
  have hn := (hden (by rw [abs_of_nonneg hq])).ne'
  field_simp
  ring

/-- Area for the standard hyperbolic metric of curvature –1 and volume dx dy / y². -/
theorem volume_hyperbolic_ball (p : ℍ) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball p r) = ENNReal.ofReal (2 * π * (Real.cosh r - 1)) := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) I p
  have hm : volume (ball p r) = volume (ball I r) := by
    rw [← hg, ← Metric.smul_ball]
    exact measure_smul volume (g : GL (Fin 2) ℝ) _
  rw [hm, area_at_mark_integral hr,
    radial_disk_integral (diskRadius_nonneg _) (diskRadius_lt_one _), diskRadius_sq]
  congr 1
  have hc := Real.cosh_pos r
  field_simp
  ring

end UpperHalfPlane

end

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
/-! # The first volume radius in the hyperbolic plane times a short circle

Lengths are measured in the curvature radius of the hyperbolic plane. If the
circumference tends to zero, the first radius at which the normalized volume
of the product ball reaches 11π/12 is asymptotic to one circumference.
-/

noncomputable section

open Set WithLp MeasureTheory Filter
open scoped ENNReal Real UpperHalfPlane Topology

namespace Metric.CircleProduct

variable {ℓ : ℝ}

/-- The base section of a product ball vanishes when the vertical distance is too large. -/
theorem ball_slice_of_metric_base {X : Type*} [MetricSpace X] (p : CircleProduct X ℓ) {b : ℝ}
    (hb : 0 ≤ b) (z : AddCircle ℓ) :
    (fun x => toLp 2 (x, z)) ⁻¹' ball p b =
      ball p.fst (√(b ^ 2 - dist z p.snd ^ 2)) := by
  ext x
  change dist (toLp 2 (x, z)) p < b ↔ dist x p.fst < _
  have hd (u v : CircleProduct X ℓ) :
      dist u v = √(dist u.fst v.fst ^ 2 + dist u.snd v.snd ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow] using
      (prod_dist_eq_add (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u v)
  rw [hd, Real.sqrt_lt (by positivity) hb, Real.lt_sqrt dist_nonneg]
  change dist x p.fst ^ 2 + dist z p.snd ^ 2 < b ^ 2 ↔ _
  constructor <;> intro h <;> linarith

/-- Actual area of a hyperbolic disk above a fixed circle coordinate integrated
over one arclength period. The truncated square root handles empty slices. -/
theorem hyperbolic_ball_measure_integral [hℓ : Fact (0 < ℓ)] (p : CircleProduct ℍ ℓ)
    {b : ℝ} (hb : 0 ≤ b) :
    measure volume ℓ (ball p b) = ∫⁻ z in Ioc (-(ℓ / 2)) (ℓ / 2),
      ENNReal.ofReal (2 * π * (Real.cosh (√(b ^ 2 - z ^ 2)) - 1)) := by
  rw [measure, Measure.map_apply (MeasurableEquiv.toLp 2 _).measurable measurableSet_ball,
    Measure.prod_apply_symm ((MeasurableEquiv.toLp 2 _).measurable measurableSet_ball)]
  let A : ℝ → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (2 * π * (Real.cosh (√(b ^ 2 - u ^ 2)) - 1))
  calc
    _ = ∫⁻ z : AddCircle ℓ, A ‖z - p.snd‖ := by
      apply lintegral_congr
      intro z
      change volume ((fun x => toLp 2 (x, z)) ⁻¹' ball p b) = _
      rw [ball_slice_of_metric_base p hb,
        UpperHalfPlane.volume_hyperbolic_ball _ (Real.sqrt_nonneg _),
        dist_eq_norm]
    _ = ∫⁻ z : AddCircle ℓ, A ‖z‖ :=
      lintegral_sub_right_eq_self (fun z : AddCircle ℓ => A ‖z‖) _
    _ = _ := by
      rw [← AddCircle.lintegral_preimage ℓ (-(ℓ / 2)), show -(ℓ / 2) + ℓ = ℓ / 2 by ring]
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro z hz
      have hzabs : |z| ≤ |ℓ| / 2 := by
        rw [abs_of_pos hℓ.out, abs_le]
        exact ⟨hz.1.le, hz.2⟩
      dsimp only [A]
      rw [(AddCircle.norm_coe_eq_abs_iff ℓ hℓ.out.ne').mpr hzabs, sq_abs]

private theorem sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  have heq : (∫ x in (0 : ℝ)..t, Real.cosh x) = Real.sinh t := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.sinh) (fun x _ => Real.hasDerivAt_sinh x)
      (Real.continuous_cosh.intervalIntegrable 0 t)
  rw [← heq]
  calc
    _ ≤ ∫ _ in (0 : ℝ)..t, Real.cosh t :=
      intervalIntegral.integral_mono_on ht (Real.continuous_cosh.intervalIntegrable _ _)
        intervalIntegrable_const (fun x hx => Real.cosh_le_cosh.mpr
          (by rw [abs_of_nonneg hx.1, abs_of_nonneg ht]; exact hx.2))
    _ = _ := by simp

private theorem disk_area_bounds {y b : ℝ} (hy : 0 ≤ y) (hb : y ≤ b) :
    y ^ 2 ≤ 2 * (Real.cosh y - 1) ∧ 2 * (Real.cosh y - 1) ≤ Real.cosh (b / 2) ^ 2 * y ^ 2 := by
  let t := y / 2
  have ht : 0 ≤ t := div_nonneg hy (by norm_num)
  have ht' : 2 * t = y := by dsimp [t]; ring
  have hrewrite : 2 * (Real.cosh y - 1) = 4 * Real.sinh t ^ 2 := by
    rw [← ht', Real.cosh_two_mul, Real.cosh_sq]
    ring
  have hlo := (sq_le_sq₀ ht ((Real.sinh_nonneg_iff).mpr ht)).mpr
    (Real.self_le_sinh_iff.mpr ht)
  have hcb : Real.cosh t ≤ Real.cosh (b / 2) := Real.cosh_le_cosh.mpr
    (by rw [abs_of_nonneg ht, abs_of_nonneg (by linarith : 0 ≤ b / 2)]; dsimp [t]; linarith)
  have hhi := (sq_le_sq₀ (Real.sinh_nonneg_iff.mpr ht)
    (mul_nonneg ht (Real.cosh_pos (b / 2)).le)).mpr
    ((sinh_le_mul_cosh ht).trans (mul_le_mul_of_nonneg_left hcb ht))
  rw [hrewrite, ← ht']
  constructor <;> nlinarith

private theorem slice_area_bounds {b z : ℝ} (hb : 0 ≤ b) :
    let v := b ^ 2 - z ^ 2
    let curved := ENNReal.ofReal (2 * π * (Real.cosh (√v) - 1))
    let flat := ENNReal.ofReal (π * v)
    flat ≤ curved ∧ curved ≤ ENNReal.ofReal (Real.cosh (b / 2) ^ 2) * flat := by
  dsimp only
  by_cases hv : 0 ≤ b ^ 2 - z ^ 2
  · have hs := disk_area_bounds (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr
      ⟨hb, show b ^ 2 - z ^ 2 ≤ b ^ 2 by linarith [sq_nonneg z]⟩)
    rw [Real.sq_sqrt hv] at hs
    rw [← ENNReal.ofReal_mul (by positivity)]
    constructor <;> apply ENNReal.ofReal_le_ofReal
    · linarith [mul_le_mul_of_nonneg_left hs.1 Real.pi_pos.le]
    · linarith [mul_le_mul_of_nonneg_left hs.2 Real.pi_pos.le]
  · have hf := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (le_of_not_ge hv)
    simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hv), ENNReal.ofReal_of_nonpos hf]

/-- At scale b the hyperbolic product ball lies between the flat ball volume
and cosh(b/2)² times the same flat volume. Both centers are arbitrary. -/
theorem hyperbolic_ball_volume_comparison [Fact (0 < ℓ)] (p : CircleProduct ℍ ℓ)
    (q : CircleProduct (EuclideanSpace ℝ (Fin 2)) ℓ) {b : ℝ} (hb : 0 ≤ b) :
    measure volume ℓ (ball q b) ≤ measure volume ℓ (ball p b) ∧
      measure volume ℓ (ball p b) ≤ ENNReal.ofReal (Real.cosh (b / 2) ^ 2) *
        measure volume ℓ (ball q b) := by
  rw [hyperbolic_ball_measure_integral p hb, flat_ball_measure_integral q hb,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ⟨lintegral_mono fun _ => (slice_area_bounds hb).1,
    lintegral_mono fun _ => (slice_area_bounds hb).2⟩

private theorem disk_area_quartic_lower {y : ℝ} (hy : 0 ≤ y) :
    y ^ 2 + y ^ 4 / 16 ≤ 2 * (Real.cosh y - 1) := by
  let t := y / 4
  have ht : 0 ≤ t := div_nonneg hy (by norm_num)
  have hfour : 2 * (2 * t) = y := by dsimp [t]; ring
  have h := (sq_le_sq₀ ht (Real.sinh_nonneg_iff.mpr ht)).mpr (Real.self_le_sinh_iff.mpr ht)
  have hquad := (sq_le_sq₀ (sq_nonneg t) (sq_nonneg (Real.sinh t))).mpr h
  rw [← hfour, Real.cosh_two_mul, Real.cosh_sq, Real.sinh_two_mul]
  nlinarith [Real.cosh_sq (x := t),
    congrArg (fun u : ℝ => Real.sinh t ^ 2 * u) (Real.cosh_sq (x := t))]

/-- For a ball meeting every circle height, the excess above the flat volume
has a positive explicit lower bound as soon as b exceeds half a circumference. -/
theorem hyperbolic_ball_quartic_lower [hℓ : Fact (0 < ℓ)] (p : CircleProduct ℍ ℓ)
    (q : CircleProduct (EuclideanSpace ℝ (Fin 2)) ℓ) {b : ℝ} (hb : ℓ / 2 ≤ b) :
    measure volume ℓ (ball q b) +
      ENNReal.ofReal (π / 16 * (b ^ 2 - (ℓ / 2) ^ 2) ^ 2 * ℓ) ≤ measure volume ℓ (ball p b) := by
  have hℓpos := hℓ.out
  have hl : 0 ≤ ℓ / 2 := by positivity
  let c := π / 16 * (b ^ 2 - (ℓ / 2) ^ 2) ^ 2
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hint : ∫⁻ _ in Ioc (-(ℓ / 2)) (ℓ / 2), ENNReal.ofReal c = ENNReal.ofReal (c * ℓ) := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, ← ENNReal.ofReal_mul hc0]
    congr 2
    ring
  rw [flat_ball_measure_integral q (hl.trans hb), hyperbolic_ball_measure_integral p (hl.trans hb)]
  change _ + ENNReal.ofReal (c * ℓ) ≤ _
  rw [← hint, ← lintegral_add_right _ measurable_const]
  apply setLIntegral_mono' measurableSet_Ioc
  intro z hz
  have hzsq : z ^ 2 ≤ (ℓ / 2) ^ 2 := sq_le_sq' hz.1.le hz.2
  have hbbase : 0 ≤ b ^ 2 - (ℓ / 2) ^ 2 := sub_nonneg.mpr ((sq_le_sq₀ hl (hl.trans hb)).mpr hb)
  have hv : 0 ≤ b ^ 2 - z ^ 2 := by linarith
  have hroot := Real.sq_sqrt hv
  have harea := disk_area_quartic_lower (Real.sqrt_nonneg (b ^ 2 - z ^ 2))
  have hv4 : √(b ^ 2 - z ^ 2) ^ 4 = (b ^ 2 - z ^ 2) ^ 2 :=
    (pow_mul (√(b ^ 2 - z ^ 2)) 2 2).trans (congrArg (fun u : ℝ => u ^ 2) hroot)
  rw [hv4, hroot] at harea
  have hsmall := (sq_le_sq₀ hbbase hv).mpr (show b ^ 2 - (ℓ / 2) ^ 2 ≤ b ^ 2 - z ^ 2 by linarith)
  rw [← ENNReal.ofReal_add (mul_nonneg Real.pi_pos.le hv) hc0]
  apply ENNReal.ofReal_le_ofReal
  dsimp [c]
  linarith [mul_le_mul_of_nonneg_left harea Real.pi_pos.le,
    mul_le_mul_of_nonneg_left hsmall Real.pi_pos.le]

/-- Positive radii at which the actual normalized product-ball volume is at most 11π/12. -/
def hyperbolicDetectionRadii [Fact (0 < ℓ)] (p : CircleProduct ℍ ℓ) : Set ℝ :=
  {b | 0 < b ∧ measure volume ℓ (ball p b) ≤ ENNReal.ofReal ((11 * π / 12) * b ^ 3)}

/-- Infimum of the detected radii. The first-radius theorem below proves attainment
whenever the set is nonempty and proves nonemptiness for short circumferences. -/
def firstHyperbolicVolumeRadius [Fact (0 < ℓ)] (p : CircleProduct ℍ ℓ) : ℝ :=
  sInf (hyperbolicDetectionRadii p)

/-- Every detected radius is at least one circumference. -/
theorem circumference_le_of_hyperbolic_detection [Fact (0 < ℓ)] (p : CircleProduct ℍ ℓ)
    {b : ℝ} (hb : b ∈ hyperbolicDetectionRadii p) : ℓ ≤ b := by
  let q : CircleProduct (EuclideanSpace ℝ (Fin 2)) ℓ := toLp 2 (0, 0)
  exact (flat_ball_detection_iff q hb.1).mp
    ((hyperbolic_ball_volume_comparison p q hb.1.le).1.trans hb.2)

/-- The hyperbolic base has strictly more area than the flat base at one full
circumference. Hence the actual first radius lies strictly beyond that value. -/
theorem circumference_lt_of_hyperbolic_detection [hℓ : Fact (0 < ℓ)] (p : CircleProduct ℍ ℓ)
    {b : ℝ} (hb : b ∈ hyperbolicDetectionRadii p) : ℓ < b := by
  refine lt_of_le_of_ne (circumference_le_of_hyperbolic_detection p hb) ?_
  rintro rfl
  have hpos := hℓ.out
  let q : CircleProduct (EuclideanSpace ℝ (Fin 2)) ℓ := toLp 2 (0, 0)
  have hhalf : ℓ / 2 ≤ ℓ := by linarith
  have h := (hyperbolic_ball_quartic_lower p q hhalf).trans hb.2
  have hflat : 0 ≤ π * ℓ * ℓ ^ 2 - π * ℓ ^ 3 / 12 := by
    nlinarith [mul_pos Real.pi_pos (pow_pos hpos 3)]
  rw [flat_ball_volume_after_wrap q hhalf, ← ENNReal.ofReal_add hflat (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  nlinarith [mul_pos Real.pi_pos (pow_pos hpos 5)]

/-- An approaching sequence of detected radii gives detection at its infimum.
Only monotonicity of measure and continuity of the cubic threshold are needed. -/
theorem isLeast_firstHyperbolicVolumeRadius [hℓ : Fact (0 < ℓ)] (p : CircleProduct ℍ ℓ)
    (h : (hyperbolicDetectionRadii p).Nonempty) :
    IsLeast (hyperbolicDetectionRadii p) (firstHyperbolicVolumeRadius p) := by
  have hl : ℓ ∈ lowerBounds (hyperbolicDetectionRadii p) :=
    fun _ hb => circumference_le_of_hyperbolic_detection p hb
  have hbd : BddBelow (hyperbolicDetectionRadii p) := ⟨ℓ, hl⟩
  have hlow := le_csInf h hl
  refine ⟨⟨hℓ.out.trans_le hlow, ?_⟩, fun _ hb => csInf_le hbd hb⟩
  obtain ⟨u, _, hu, hmem⟩ := exists_seq_tendsto_sInf h hbd
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (ENNReal.tendsto_ofReal
    ((hu.pow 3).const_mul (11 * π / 12)))
  apply Eventually.of_forall
  intro n
  have hsub : ball p (firstHyperbolicVolumeRadius p) ⊆ ball p (u n) :=
    ball_subset_ball (csInf_le hbd (hmem n))
  exact (measure_mono hsub).trans (hmem n).2

private theorem cosh_half_sq_bound {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    Real.cosh (b / 2) ^ 2 ≤ 1 + b ^ 2 / 3 := by
  let t := b / 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 / 2 := by dsimp [t]; linarith
  have ht2 : t ^ 2 ≤ 1 / 4 := by
    nlinarith [(sq_le_sq₀ ht (by norm_num : 0 ≤ (1 : ℝ) / 2)).mpr ht1]
  have hhalf : Real.cosh (t / 2) ^ 2 ≤ Real.cosh t := by
    conv_rhs => rw [← show 2 * (t / 2) = t by ring, Real.cosh_two_mul]
    linarith [sq_nonneg (Real.sinh (t / 2))]
  have hc : Real.cosh t ≤ 8 / 7 := by
    have h := (disk_area_bounds ht (le_refl t)).2.trans
      (mul_le_mul_of_nonneg_right hhalf (sq_nonneg t))
    nlinarith [mul_le_mul_of_nonneg_left ht2 (Real.cosh_pos t).le]
  have hss := (sq_le_sq₀ (Real.sinh_nonneg_iff.mpr ht) (by positivity : 0 ≤ t * (8 / 7))).mpr
    ((sinh_le_mul_cosh ht).trans (mul_le_mul_of_nonneg_left hc ht))
  change Real.cosh t ^ 2 ≤ _
  rw [Real.cosh_sq]
  dsimp [t] at hss
  nlinarith [sq_nonneg b]

/-- For any circumference in the range shown in Figure 1.8, a specified ball
already has volume strictly below the detection threshold. -/
theorem hyperbolic_ball_volume_lt_at_upper_radius [hℓ : Fact (0 < ℓ)] (p : CircleProduct ℍ ℓ)
    (hsmall : ℓ ≤ 1 / 2) :
    measure volume ℓ (ball p ((1 + ℓ ^ 2) * ℓ)) <
      ENNReal.ofReal ((11 * π / 12) * ((1 + ℓ ^ 2) * ℓ) ^ 3) := by
  let s := 1 + ℓ ^ 2
  have hℓ0 := hℓ.out
  have hs : 1 < s := by dsimp [s]; linarith [sq_pos_of_pos hℓ0]
  have hs0 := zero_lt_one.trans hs
  have hmax : s ≤ 5 / 4 := by
    have h2 := (sq_le_sq₀ hℓ0.le (by norm_num : 0 ≤ (1 : ℝ) / 2)).mpr hsmall
    dsimp [s]; linarith
  have hb1 : s * ℓ ≤ 1 := by nlinarith [mul_le_mul hmax hsmall hℓ0.le (by norm_num)]
  have hh := cosh_half_sq_bound (mul_nonneg hs0.le hℓ0.le) hb1
  have hco : Real.cosh (s * ℓ / 2) ^ 2 ≤ 1 + (25 / 48) * ℓ ^ 2 := by
    have hs2 := (sq_le_sq₀ hs0.le (by norm_num : 0 ≤ (5 : ℝ) / 4)).mpr hmax
    nlinarith [mul_le_mul_of_nonneg_right hs2 (sq_nonneg ℓ)]
  have hs2 : 1 ≤ s ^ 2 := by nlinarith [sq_nonneg (s-1)]
  have hfac : 9 * s ^ 2 ≤ 11 * s ^ 2 - s - 1 := by nlinarith [sq_nonneg (s-1)]
  have hgap : Real.cosh (s * ℓ / 2) ^ 2 * (s ^ 2 - 1/12) < (11/12) * s ^ 3 := by
    calc
      _ ≤ (1 + (25 / 48) * ℓ ^ 2) * (s ^ 2 - 1/12) :=
        mul_le_mul_of_nonneg_right hco (by linarith)
      _ < (11/12) * s ^ 3 := by
        have hfac' := mul_le_mul_of_nonneg_left hfac (sq_nonneg ℓ)
        have hsp : ℓ ^ 2 = s - 1 := by dsimp [s]; ring
        rw [hsp] at hfac' ⊢
        nlinarith [mul_pos (sub_pos.mpr hs) (sq_pos_of_pos hs0)]
  let q : CircleProduct (EuclideanSpace ℝ (Fin 2)) ℓ := toLp 2 (0, 0)
  have hb := mul_pos hs0 hℓ0
  refine (hyperbolic_ball_volume_comparison p q hb.le).2.trans_lt ?_
  rw [flat_ball_volume_after_wrap q (show ℓ / 2 ≤ s * ℓ by
    nlinarith [mul_pos (sub_pos.mpr hs) hℓ0]), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  linarith [mul_lt_mul_of_pos_right hgap (mul_pos Real.pi_pos (pow_pos hℓ0 3))]

/-- Explicit control in every frame of the product model, where ℓ ≤ 1/2 in
curvature units. The first radius lies in the interval (ℓ, ℓ(1 + ℓ²)]. -/
theorem first_hyperbolic_volume_radius_bounds [hℓ : Fact (0 < ℓ)] (p : CircleProduct ℍ ℓ)
    (hsmall : ℓ ≤ 1 / 2) :
    IsLeast (hyperbolicDetectionRadii p) (firstHyperbolicVolumeRadius p) ∧
      ℓ < firstHyperbolicVolumeRadius p ∧ firstHyperbolicVolumeRadius p ≤ (1 + ℓ ^ 2) * ℓ := by
  have hℓ0 := hℓ.out
  have hdet : (1 + ℓ ^ 2) * ℓ ∈ hyperbolicDetectionRadii p :=
    ⟨by positivity, (hyperbolic_ball_volume_lt_at_upper_radius p hsmall).le⟩
  have hfirst := isLeast_firstHyperbolicVolumeRadius p ⟨_, hdet⟩
  exact ⟨hfirst, circumference_lt_of_hyperbolic_detection p hfirst.1, hfirst.2 hdet⟩

/-- At the first detected radius the threshold is an equality. -/
theorem hyperbolic_ball_volume_at_first_radius [Fact (0 < ℓ)] (p : CircleProduct ℍ ℓ)
    (h : (hyperbolicDetectionRadii p).Nonempty) :
    measure volume ℓ (ball p (firstHyperbolicVolumeRadius p)) =
      ENNReal.ofReal ((11 * π / 12) * (firstHyperbolicVolumeRadius p) ^ 3) := by
  let a := firstHyperbolicVolumeRadius p
  have hfirst := isLeast_firstHyperbolicVolumeRadius p h
  refine hfirst.1.2.antisymm ?_
  by_contra! hlt
  have hthreshold : Continuous (fun b : ℝ => ENNReal.ofReal ((11 * π / 12) * b ^ 3)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hnear : ∀ᶠ b in 𝓝[<] a, measure volume ℓ (ball p a) <
      ENNReal.ofReal ((11 * π / 12) * b ^ 3) :=
    ((hthreshold.tendsto a).eventually_const_lt hlt).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ b in 𝓝[<] a, 0 < b :=
    (eventually_gt_nhds hfirst.1.1).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hb, hb0, (hba : b < a)⟩ := (hnear.and (hpos.and self_mem_nhdsWithin)).exists
  have hsmaller : b ∈ hyperbolicDetectionRadii p :=
    ⟨hb0, ((measure_mono (ball_subset_ball hba.le)).trans_lt hb).le⟩
  exact hba.not_ge (hfirst.2 hsmaller)

private theorem scaled_flat_gap {s : ℝ} (hs : 1 < s) :
    π * (s ^ 2 - 1 / 12) < (11 * π / 12) * s ^ 3 := by
  have hs2 : 0 < 11 * s ^ 2 - s - 1 := by nlinarith [sq_nonneg (s - 1)]
  have h := mul_pos Real.pi_pos (mul_pos (sub_pos.mpr hs) hs2)
  nlinarith

/-- At every fixed multiple s > 1 of the circumference, small circles give
strict detection, uniformly in the moving centers. -/
theorem eventually_hyperbolic_detection {ι : Type*} {L : Filter ι} (circ : ι → ℝ)
    [∀ i, Fact (0 < circ i)] (p : (i : ι) → CircleProduct ℍ (circ i))
    (hcirc : Tendsto circ L (𝓝 0)) {s : ℝ} (hs : 1 < s) :
    ∀ᶠ i in L, measure volume (circ i) (ball (p i) (s * circ i)) <
      ENNReal.ofReal ((11 * π / 12) * (s * circ i) ^ 3) := by
  let v := π * (s ^ 2 - 1 / 12)
  have harg : Tendsto (fun i => s * circ i) L (𝓝 0) := by simpa using hcirc.const_mul s
  have hhalf : Tendsto (fun i => s * circ i / 2) L (𝓝 0) := by simpa using harg.div_const 2
  have hf : Tendsto (fun i => Real.cosh (s * circ i / 2) ^ 2 * v) L (𝓝 v) := by
    simpa using ((((Real.continuous_cosh.tendsto 0).comp hhalf).pow 2).mul_const v)
  filter_upwards [hf.eventually_lt_const (scaled_flat_gap hs)] with i hi
  have hℓ := Fact.out (p := 0 < circ i)
  have hs0 : 0 < s := zero_lt_one.trans hs
  let q : CircleProduct (EuclideanSpace ℝ (Fin 2)) (circ i) := toLp 2 (0, 0)
  have hscale : circ i / 2 ≤ s * circ i := by nlinarith [mul_pos (sub_pos.mpr hs) hℓ]
  refine (hyperbolic_ball_volume_comparison (p i) q (mul_nonneg hs0.le hℓ.le)).2.trans_lt ?_
  rw [flat_ball_volume_after_wrap q hscale, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have h := mul_lt_mul_of_pos_right hi (pow_pos hℓ 3)
  dsimp [v] at h
  linarith

/-- For any family of positive circumferences tending to zero the first detected
radius exists eventually, and its ratio to the circumference tends to one.
The base and circle coordinates of the centers may both vary with the family. -/
theorem first_hyperbolic_volume_radius {ι : Type*} {L : Filter ι} (circ : ι → ℝ)
    [∀ i, Fact (0 < circ i)] (p : (i : ι) → CircleProduct ℍ (circ i))
    (hcirc : Tendsto circ L (𝓝 0)) :
    (∀ᶠ i in L, IsLeast (hyperbolicDetectionRadii (p i)) (firstHyperbolicVolumeRadius (p i))) ∧
      Tendsto (fun i => firstHyperbolicVolumeRadius (p i) / circ i) L (𝓝 1) := by
  have hmem {s : ℝ} (hs : 1 < s) : ∀ᶠ i in L, s * circ i ∈ hyperbolicDetectionRadii (p i) := by
    filter_upwards [eventually_hyperbolic_detection circ p hcirc hs] with i hi
    exact ⟨mul_pos (zero_lt_one.trans hs) (Fact.out (p := 0 < circ i)), hi.le⟩
  have hr : ∀ᶠ i in L,
      IsLeast (hyperbolicDetectionRadii (p i)) (firstHyperbolicVolumeRadius (p i)) := by
    filter_upwards [hmem (s := 2) (by norm_num)] with i hi
    exact isLeast_firstHyperbolicVolumeRadius (p i) ⟨_, hi⟩
  refine ⟨hr, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    filter_upwards [hr] with i h
    apply ha.trans_le
    rw [le_div_iff₀ (Fact.out (p := 0 < circ i)), one_mul]
    exact circumference_le_of_hyperbolic_detection (p i) h.1
  · intro b hb
    obtain ⟨s, hs, hsb⟩ := exists_between hb
    filter_upwards [hmem hs, hr] with i hi h
    exact lt_of_le_of_lt ((div_le_iff₀ (Fact.out (p := 0 < circ i))).mpr (h.2 hi)) hsb

/-- For each fixed positive circumference, the normalized volumes of very large
balls grow without bound. Thus the first detection has a genuine geometric role. -/
theorem hyperbolic_ball_volume_ratio_atTop [hℓ : Fact (0 < ℓ)] (p : CircleProduct ℍ ℓ) :
    Tendsto (fun b : ℝ => (measure volume ℓ).real (ball p b) / b ^ 3) atTop atTop := by
  have hℓ0 := hℓ.out
  let q : CircleProduct (EuclideanSpace ℝ (Fin 2)) ℓ := toLp 2 (0, 0)
  apply tendsto_atTop_mono' atTop (f₁ := fun b : ℝ => (9 * π * ℓ / 256) * b) ?_
    ((tendsto_const_mul_atTop_of_pos (by positivity)).mpr tendsto_id)
  filter_upwards [eventually_ge_atTop ℓ] with b hb
  have hb0 := hℓ0.trans_le hb
  have hquart := hyperbolic_ball_quartic_lower p q (show ℓ / 2 ≤ b by linarith)
  have hfinite : measure volume ℓ (ball p b) ≠ ∞ := by
    refine ((hyperbolic_ball_volume_comparison p q hb0.le).2.trans_lt ?_).ne
    rw [flat_ball_volume q hb0.le]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hterm : 0 ≤ π / 16 * (b ^ 2 - (ℓ / 2) ^ 2) ^ 2 * ℓ := by positivity
  have hreal := ENNReal.toReal_mono hfinite (le_trans (le_add_self) hquart)
  rw [ENNReal.toReal_ofReal hterm] at hreal
  rw [le_div_iff₀ (pow_pos hb0 3)]
  have hlsq := (sq_le_sq₀ hℓ0.le hb0.le).mpr hb
  have h3 : 3 * b ^ 2 / 4 ≤ b ^ 2 - (ℓ / 2) ^ 2 := by linarith
  have hpos : 0 ≤ 3 * b ^ 2 / 4 := by positivity
  have hh := (sq_le_sq₀ hpos (hpos.trans h3)).mpr h3
  change _ ≤ (measure volume ℓ (ball p b)).toReal
  linarith [mul_le_mul_of_nonneg_left hh (mul_nonneg Real.pi_pos.le hℓ0.le)]

/-- Continuity of the volume of positive-radius product balls follows from the
fixed integration interval and the continuous hyperbolic disk-area integrand. -/
theorem continuousOn_hyperbolic_ball_volume [hℓ : Fact (0 < ℓ)] (p : CircleProduct ℍ ℓ) :
    ContinuousOn (fun b : ℝ => (measure volume ℓ).real (ball p b)) (Ioi 0) := by
  let A : ℝ → ℝ → ℝ := fun b z => 2 * π * (Real.cosh (√(b ^ 2 - z ^ 2)) - 1)
  have hc : Continuous (Function.uncurry A) := by
    dsimp [Function.uncurry, A]; fun_prop
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc (-(ℓ / 2)) (ℓ / 2)).continuousOn.congr
  intro b hb
  have hℓ0 := hℓ.out
  have hpos (z : ℝ) : 0 ≤ A b z := mul_nonneg (by positivity)
    (sub_nonneg.mpr (Real.one_le_cosh _))
  have hca : Continuous (A b) := by dsimp [A]; fun_prop
  have ha : -(ℓ / 2) ≤ ℓ / 2 := by linarith
  change (measure volume ℓ).real (ball p b) = ∫ z in (-(ℓ / 2))..(ℓ / 2), A b z
  rw [intervalIntegral.integral_of_le ha, Measure.real_def,
    hyperbolic_ball_measure_integral p hb.le]
  change (∫⁻ z in _, ENNReal.ofReal (A b z)).toReal = _
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hca.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (ae_of_all _ hpos),
    ENNReal.toReal_ofReal (integral_nonneg hpos)]

/-- Large hyperbolic disks force the normalized product-ball volume to attain
the threshold again at some radius beyond the explicit small-radius bound. -/
theorem exists_outer_hyperbolic_threshold_radius [hℓ : Fact (0 < ℓ)] (p : CircleProduct ℍ ℓ)
    (hsmall : ℓ ≤ 1 / 2) :
    ∃ b > (1 + ℓ ^ 2) * ℓ, (measure volume ℓ).real (ball p b) / b ^ 3 = 11 * π / 12 := by
  let a := (1 + ℓ ^ 2) * ℓ
  have hℓ0 := hℓ.out
  have ha : 0 < a := by dsimp [a]; positivity
  let f (b : ℝ) := (measure volume ℓ).real (ball p b) / b ^ 3
  let w := 11 * π / 12
  have hlow : f a < w := by
    have hlevel := hyperbolic_ball_volume_lt_at_upper_radius p hsmall
    have hinf := (hlevel.trans ENNReal.ofReal_lt_top).ne
    have h := (ENNReal.toReal_lt_toReal hinf ENNReal.ofReal_ne_top).2 hlevel
    change (measure volume ℓ).real (ball p a) < (ENNReal.ofReal (w * a ^ 3)).toReal at h
    have hw : 0 ≤ w := by dsimp [w]; positivity
    rw [ENNReal.toReal_ofReal (mul_nonneg hw (pow_nonneg ha.le 3))] at h
    exact (div_lt_iff₀ (pow_pos ha 3)).mpr h
  obtain ⟨B, hB, hfB⟩ := ((eventually_gt_atTop a).and
    ((hyperbolic_ball_volume_ratio_atTop p).eventually_gt_atTop w)).exists
  have hcont : ContinuousOn f (Icc a B) :=
    ((continuousOn_hyperbolic_ball_volume p).mono fun _ hx => ha.trans_le hx.1).div
      (continuous_pow 3).continuousOn (fun _ hx => pow_ne_zero _ (ha.trans_le hx.1).ne')
  obtain ⟨b, hb, heq⟩ := intermediate_value_Icc hB.le hcont ⟨hlow.le, hfB.le⟩
  exact ⟨b, lt_of_le_of_ne hb.1 (fun h => hlow.ne ((congrArg f (show a = b from h)).trans heq)),
    heq⟩

end Metric.CircleProduct

end
