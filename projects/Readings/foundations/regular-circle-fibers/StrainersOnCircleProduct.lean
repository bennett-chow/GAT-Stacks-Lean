/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! # Smoothing two distance coordinates on a flat collapsing cylinder

The metric is the ℓ² product of the usual Euclidean complex plane and a
metric additive circle. The smoothing averages the actual squared distance
over translates of each reference point in the short circle.
-/

noncomputable section
open Set Filter MeasureTheory WithLp
open scoped Topology ENNReal ContDiff

namespace RicciFlow.Geometrization.StrainersOnCircleProduct

abbrev Model (ℓ : ℝ) := WithLp 2 (ℂ × AddCircle ℓ)

def point {ℓ : ℝ} (X : ℂ) (z : AddCircle ℓ) : Model ℓ := toLp 2 (X, z)

/-- The squared distance in the ℓ² product of a Euclidean plane and a
circle, in the original metric of both factors. -/
-- BEGIN READER squared_product_distance
theorem squared_product_distance {ℓ : ℝ} (X A : ℂ) (z q : AddCircle ℓ) :
    dist (point X z) (point A q) ^ 2 = dist X A ^ 2 + dist z q ^ 2 := by
  rw [prod_dist_eq_of_L2, Real.sq_sqrt (by positivity)]
  rfl
-- END READER squared_product_distance

/-- The straight segment to one of the two closest lifts of the remote
point, with sign choosing the two vertical displacements. -/
def liftSegment (ℓ L σ t : ℝ) : Model ℓ :=
  point (⟨L * t, 0⟩ : ℂ) ((ℓ / 2 + σ * (ℓ / 2) * t : ℝ) : AddCircle ℓ)

/-- Each lifted segment descends to an actual distance-realizing
geodesic. The formula holds for every two parameters in the full
interval, up to the common constant speed. -/
-- BEGIN READER cut_segment_minimizes
theorem cut_segment_minimizes {ℓ L σ s t : ℝ} (hℓ : 0 < ℓ) (hσ : |σ| = 1)
    (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    dist (liftSegment ℓ L σ s) (liftSegment ℓ L σ t) =
      |s-t| * Real.sqrt (L^2 + (ℓ / 2)^2) := by
  have hparam : |s - t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1,ht.2], by linarith [hs.2,ht.1]⟩
  let z := σ * (ℓ / 2) * (s - t)
  have hz : |z| ≤ |ℓ| / 2 := by
    dsimp [z]
    rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos (half_pos hℓ), abs_of_pos hℓ]
    simpa using mul_le_mul_of_nonneg_left hparam (half_pos hℓ).le
  have hc : dist (((ℓ / 2 + σ * (ℓ / 2) * s : ℝ) : AddCircle ℓ))
      (((ℓ / 2 + σ * (ℓ / 2) * t : ℝ) : AddCircle ℓ)) = |z| := by
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    have he : ℓ / 2 + σ * (ℓ / 2) * s - (ℓ / 2 + σ * (ℓ / 2) * t) = z := by dsimp [z]; ring
    rw [he, (AddCircle.norm_coe_eq_abs_iff ℓ hℓ.ne').mpr hz]
  have hb : dist (⟨L*s,0⟩ : ℂ) ⟨L*t,0⟩ ^ 2 = (L * (s-t))^2 := by
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    dsimp
    ring
  have hσ₂ : σ ^ 2 = 1 := by simp only [← sq_abs σ, hσ, one_pow]
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [liftSegment, liftSegment, squared_product_distance, hc, hb]
  simp only [mul_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ L^2 + (ℓ / 2)^2)]
  rw [show z^2 = σ^2 * (ℓ / 2)^2 * (s-t)^2 by dsimp [z]; ring, hσ₂]
  ring
-- END READER cut_segment_minimizes

/-- The two sign choices join the same physical points and are separated
by half a fiber circumference halfway along the journey. -/
-- BEGIN READER two_distinct_shortest_paths
theorem two_distinct_shortest_paths {ℓ L : ℝ} (hℓ : 0 < ℓ) :
    liftSegment ℓ L 1 0 = liftSegment ℓ L (-1) 0 ∧
    liftSegment ℓ L 1 1 = liftSegment ℓ L (-1) 1 ∧
    dist (liftSegment ℓ L 1 (1/2)) (liftSegment ℓ L (-1) (1/2)) = ℓ / 2 := by
  constructor
  · simp [liftSegment]
  constructor
  · simp only [liftSegment, mul_one, one_mul, neg_one_mul]
    rw [show ℓ / 2 + ℓ / 2 = ℓ by ring, show ℓ / 2 + -(ℓ / 2) = 0 by ring]
    simp [AddCircle.coe_period]
  · apply (sq_eq_sq₀ dist_nonneg (half_pos hℓ).le).mp
    rw [liftSegment, liftSegment, squared_product_distance, dist_self, dist_eq_norm,
      ← AddCircle.coe_sub]
    have he : ℓ / 2 + 1 * (ℓ / 2) * (1/2) - (ℓ / 2 + (-1) * (ℓ / 2) * (1/2)) = ℓ / 2 := by ring
    rw [he, AddCircle.norm_half_period_eq, abs_of_pos hℓ]
    ring
-- END READER two_distinct_shortest_paths

/-- The shortest arclength from a displaced antipode to zero. Both
linear branches take the same value at s = 0. -/
-- BEGIN READER opposite_arclength
theorem opposite_arclength {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : |s| ≤ ℓ / 2) :
    ‖((ℓ / 2 + s : ℝ) : AddCircle ℓ)‖ = ℓ / 2 - |s| := by
  rw [abs_le] at hs
  by_cases hz : s ≤ 0
  · have hb : |ℓ / 2 + s| ≤ |ℓ|/2 := by rw [abs_of_pos hℓ, abs_le]; constructor <;> linarith
    rw [(AddCircle.norm_coe_eq_abs_iff ℓ hℓ.ne').mpr hb, abs_of_nonneg (by linarith),
      abs_of_nonpos hz]
    ring
  · have hz' : 0 < s := lt_of_not_ge hz
    have hb : |s - ℓ / 2| ≤ |ℓ|/2 := by rw [abs_of_pos hℓ, abs_le]; constructor <;> linarith
    have he : ((ℓ / 2 + s : ℝ) : AddCircle ℓ) = ↑(s - ℓ / 2) := by
      convert AddCircle.coe_add_period ℓ (s - ℓ / 2) using 2
      ring
    rw [he, (AddCircle.norm_coe_eq_abs_iff ℓ hℓ.ne').mpr hb, abs_of_nonpos (by linarith),
      abs_of_pos hz']
    ring
-- END READER opposite_arclength

/-- The raw distance function really fails to be differentiable along the
short factor at its antipode, even with a remote horizontal reference. -/
-- BEGIN READER antipodal_distance_not_differentiable
theorem antipodal_distance_not_differentiable {ℓ : ℝ} (hℓ : 0 < ℓ) (X A : ℂ) :
    ¬ DifferentiableAt ℝ
      (fun s : ℝ => dist (point X ((ℓ / 2 + s : ℝ) : AddCircle ℓ)) (point A 0)) 0 := by
  intro h
  let d (s : ℝ) := dist (point X ((ℓ / 2 + s : ℝ) : AddCircle ℓ)) (point A 0)
  have hsq (s : ℝ) (hs : |s| ≤ ℓ / 2) :
      d s ^ 2 - dist X A ^ 2 = (ℓ / 2 - |s|) ^ 2 := by
    simp only [d, squared_product_distance, dist_zero_right, opposite_arclength hℓ hs,
      add_sub_cancel_left]
  have hz : d 0 ^ 2 - dist X A ^ 2 ≠ 0 := by
    rw [hsq 0 (by rw [abs_zero]; linarith)]
    simp [hℓ.ne']
  have hsmooth : DifferentiableAt ℝ (fun s => ℓ / 2 - Real.sqrt (d s ^ 2 - dist X A ^ 2)) 0 :=
    (differentiableAt_const (ℓ / 2)).sub (((h.pow 2).sub_const _).sqrt hz)
  apply not_differentiableAt_abs_zero
  apply hsmooth.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hℓ)] with s hs
  have hs' : |s| ≤ ℓ / 2 := (by simpa [Metric.mem_ball, Real.dist_eq] using hs : |s| < ℓ / 2).le
  rw [hsq s hs', Real.sqrt_sq (sub_nonneg.mpr hs')]
  ring
-- END READER antipodal_distance_not_differentiable

/-- The mean of squared true distances over all fiber translates of a
remote reference point has the closed form d² + ℓ²/12. -/
-- BEGIN READER squared_distance_average
theorem squared_distance_average {ℓ : ℝ} [hℓ : Fact (0 < ℓ)] (X A : ℂ) (z : AddCircle ℓ) :
    (∫ q : AddCircle ℓ, dist (point X z) (point A q) ^ 2) / ℓ =
      dist X A ^ 2 + ℓ ^ 2 / 12 := by
  let d := dist X A
  have hs : (∫ q : AddCircle ℓ, dist (point X z) (point A q) ^ 2) =
      ∫ q : AddCircle ℓ, d ^ 2 + ‖q‖ ^ 2 := by
    simp_rw [squared_product_distance, dist_comm z, dist_eq_norm]
    simpa only [d, dist_eq_norm] using
      integral_sub_right_eq_self (μ := volume) (fun q : AddCircle ℓ => d ^ 2 + ‖q‖^2) z
  rw [hs, ← AddCircle.integral_preimage ℓ (-(ℓ / 2)), show - (ℓ / 2) + ℓ = ℓ / 2 by ring]
  have hI : ∫ q in Ioc (-(ℓ / 2)) (ℓ / 2), d ^ 2 + ‖(q : AddCircle ℓ)‖ ^ 2 =
      ∫ q in -(ℓ / 2)..(ℓ / 2), d ^ 2 + q ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith [hℓ.out])]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro q hq
    have hq' : |q| ≤ |ℓ|/2 := by rw [abs_of_pos hℓ.out, abs_le]; exact ⟨hq.1.le, hq.2⟩
    dsimp only
    rw [(AddCircle.norm_coe_eq_abs_iff ℓ hℓ.out.ne').mpr hq', sq_abs]
  rw [hI, intervalIntegral.integral_add (f := fun _ : ℝ => d ^ 2) (g := fun q : ℝ => q ^ 2)
    intervalIntegrable_const ((continuous_id.pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_pow]
  dsimp [d]
  field_simp [hℓ.out.ne']
  ring
-- END READER squared_distance_average

def radial (ℓ a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - a) ^ 2 + (p.2 - b) ^ 2 + ℓ ^ 2 / 12)

def component (ℓ a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  radial ℓ a b (0, 0) - radial ℓ a b p

/-- The pair of regular coordinate labels, each normalized to vanish on
the fiber over the origin. Its two far reference points are (L,0),(0,L).
The second parameter of the point in the short circle is free. -/
def labels (ℓ L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (component ℓ L 0 p, component ℓ 0 L p)

def row (ℓ a b : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ((a - p.1) / radial ℓ a b p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ((b - p.2) / radial ℓ a b p) • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem sq_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : ℝ) (p : ℝ × ℝ) :
    0 < (p.1 - a) ^ 2 + (p.2 - b) ^ 2 + ℓ ^ 2 / 12 := by positivity

private theorem radial_sq {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : ℝ) (p : ℝ × ℝ) :
    radial ℓ a b p ^ 2 = (p.1 - a) ^ 2 + (p.2 - b) ^ 2 + ℓ ^ 2 / 12 :=
  Real.sq_sqrt (sq_pos hℓ a b p).le

/-- The radial expression used for the labels is exactly the root mean
square of the actual product distances for this reference fiber. -/
-- BEGIN READER radial_eq_rms
theorem radial_eq_rms {ℓ : ℝ} [hℓ : Fact (0 < ℓ)] (a b : ℝ) (X : ℂ) (z : AddCircle ℓ) :
    radial ℓ a b (X.re, X.im) = Real.sqrt
      ((∫ q : AddCircle ℓ, dist (point X z) (point (⟨a,b⟩ : ℂ) q) ^ 2) / ℓ) := by
  rw [squared_distance_average, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  unfold radial
  congr 1
  simp [sq]
-- END READER radial_eq_rms

/-- At positive horizontal distance, averaging the true squared distance
changes the distance label by at most ℓ² divided by twelve times that
horizontal distance, uniformly in both positions of the short circle. -/
-- BEGIN READER rms_close_to_single_reference
theorem rms_close_to_single_reference {ℓ : ℝ} (hℓ : 0 < ℓ) {X A : ℂ}
    (hbase : 0 < dist X A) (z q : AddCircle ℓ) :
    |Real.sqrt (dist X A ^ 2 + ℓ ^ 2 / 12) - dist (point X z) (point A q)| ≤
      ℓ ^ 2 / (12 * dist X A) := by
  let b := dist X A
  let R := Real.sqrt (b ^ 2 + ℓ ^ 2 / 12)
  let S := dist (point X z) (point A q)
  let t := dist z q
  have hb : 0 < b := hbase
  have ht : 0 ≤ t := dist_nonneg
  have hshort : t ≤ ℓ / 2 := by
    simpa [t, dist_eq_norm, abs_of_pos hℓ] using
      (AddCircle.norm_le_half_period ℓ (x := z-q) hℓ.ne')
  have ht₂ : t ^ 2 ≤ (ℓ / 2) ^ 2 := (sq_le_sq₀ ht (half_pos hℓ).le).mpr hshort
  have hR : R ^ 2 = b ^ 2 + ℓ ^ 2 / 12 := Real.sq_sqrt (by positivity)
  have hS : S ^ 2 = b ^ 2 + t ^ 2 := squared_product_distance X A z q
  have hR₀ : 0 ≤ R := Real.sqrt_nonneg _
  have hS₀ : 0 ≤ S := dist_nonneg
  have hsum : 2 * b ≤ R + S := by
    have hr : b ≤ R := (sq_le_sq₀ hb.le hR₀).mp (by nlinarith [sq_nonneg ℓ])
    have hs : b ≤ S := (sq_le_sq₀ hb.le hS₀).mp (by nlinarith [sq_nonneg t])
    linarith
  have hdiff : |(R-S) * (R+S)| ≤ ℓ^2 / 6 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg ℓ]
  rw [abs_mul, abs_of_nonneg (add_nonneg hR₀ hS₀)] at hdiff
  change |R - S| ≤ ℓ ^ 2 / (12 * b)
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg (R-S))]
-- END READER rms_close_to_single_reference

private theorem component_hasFDerivAt {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (component ℓ a b) (row ℓ a b p) p := by
  have hx := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).sub_const a).pow 2
  have hy := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)).sub_const b).pow 2
  have hroot := HasFDerivAt.sqrt
    (HasFDerivAt.add_const (ℓ ^ 2 / 12) (HasFDerivAt.add hx hy)) (sq_pos hℓ a b p).ne'
  have hdiff := hroot.const_sub (radial ℓ a b (0, 0))
  apply hdiff.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [row, radial, div_eq_mul_inv, smul_eq_mul]
  ring

/-- The actual Fréchet derivative of the two smoothed RMS coordinates,
with the two displayed rows, varies on the whole horizontal plane. -/
-- BEGIN READER smooth_distance_rows
theorem smooth_distance_rows {ℓ : ℝ} (hℓ : 0 < ℓ) (L : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (labels ℓ L) ((row ℓ L 0 p).prod (row ℓ 0 L p)) p ∧
      ContDiff ℝ ∞ (labels ℓ L) := by
  constructor
  · exact (component_hasFDerivAt hℓ L 0 p).prodMk (component_hasFDerivAt hℓ 0 L p)
  · have hr (a b : ℝ) : ContDiff ℝ ∞ (radial ℓ a b) := by
      unfold radial
      apply ContDiff.sqrt _ (fun p => (sq_pos hℓ a b p).ne')
      fun_prop
    exact (contDiff_const.sub (hr L 0)).prodMk (contDiff_const.sub (hr 0 L))
-- END READER smooth_distance_rows

/-- On the side x+y<L containing the origin, the two horizontal rows
have independent images; the differential is onto both label directions. -/
-- BEGIN READER labels_submersion
theorem labels_submersion {ℓ L : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L)
    {p : ℝ × ℝ} (hp : p.1 + p.2 < L) : Function.Surjective (fderiv ℝ (labels ℓ L) p) := by
  rw [(smooth_distance_rows hℓ L p).1.fderiv]
  rintro ⟨u, v⟩
  let a := radial ℓ L 0 p
  let b := radial ℓ 0 L p
  let det := L * (L - p.1 - p.2)
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr (sq_pos hℓ L 0 p)).ne'
  have hb : b ≠ 0 := (Real.sqrt_pos.mpr (sq_pos hℓ 0 L p)).ne'
  have hdet : det ≠ 0 := (mul_pos hL (by linarith)).ne'
  refine ⟨((a * u * (L - p.2) + p.2 * b * v) / det,
    (p.1 * a * u + (L - p.1) * b * v) / det), ?_⟩
  apply Prod.ext
  all_goals simp only [ContinuousLinearMap.prod_apply, row, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, zero_sub]
  · change (L - p.1) / a * _ + -p.2 / a * _ = u
    field_simp
    dsimp [det]
    ring
  · change -p.1 / b * _ + (L - p.2) / b * _ = v
    field_simp
    dsimp [det]
    ring
-- END READER labels_submersion

/-- Equality of the two actual smoothed labels in the central half-plane
is precisely equality of the entire horizontal position. Consequently
the corresponding fibers in its product with the circle are whole circles. -/
-- BEGIN READER equal_labels_iff_horizontal_equal
theorem equal_labels_iff_horizontal_equal {ℓ L : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L)
    {p q : ℝ × ℝ} (hp : p.1 + p.2 < L) (hq : q.1 + q.2 < L) :
    labels ℓ L p = labels ℓ L q ↔ p = q := by
  constructor
  · intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change radial ℓ L 0 (0,0) - radial ℓ L 0 p = _ at h₁
    change radial ℓ 0 L (0,0) - radial ℓ 0 L p = _ at h₂
    have hx : radial ℓ L 0 p ^ 2 = radial ℓ L 0 q ^ 2 :=
      congrArg (fun z : ℝ => z^2) (sub_right_inj.mp h₁)
    have hy : radial ℓ 0 L p ^ 2 = radial ℓ 0 L q ^ 2 :=
      congrArg (fun z : ℝ => z^2) (sub_right_inj.mp h₂)
    simp only [radial_sq hℓ, sub_zero] at hx hy
    have hxy : p.1 - q.1 = p.2 - q.2 := by
      apply (mul_left_inj' hL.ne').mp
      nlinarith
    have hprod : (p.1 - q.1) * (p.1 + p.2 + q.1 + q.2 - 2 * L) = 0 := by
      linear_combination hx + (p.2 + q.2) * hxy
    have hsame := (mul_eq_zero.mp hprod).resolve_right (by linarith)
    apply Prod.ext <;> linarith
  · rintro rfl
    rfl
-- END READER equal_labels_iff_horizontal_equal

/-- The entire level in the Riemannian product is the range of the
original short circle at the chosen horizontal point. -/
-- BEGIN READER product_level_is_whole_circle
theorem product_level_is_whole_circle {ℓ L : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L)
    (X : ℂ) (hX : X.re + X.im < L) :
    {q : Model ℓ | q.fst.re + q.fst.im < L ∧
      labels ℓ L (q.fst.re, q.fst.im) = labels ℓ L (X.re, X.im)} =
      range (point X : AddCircle ℓ → Model ℓ) := by
  ext q
  constructor
  · rintro ⟨hq, he⟩
    have hpair := (equal_labels_iff_horizontal_equal hℓ hL hq hX).mp he
    have hx : q.fst = X := Complex.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)
    refine ⟨q.snd, ?_⟩
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext hx.symm rfl
  · rintro ⟨z, rfl⟩
    exact ⟨hX, rfl⟩
-- END READER product_level_is_whole_circle

end RicciFlow.Geometrization.StrainersOnCircleProduct

#print axioms RicciFlow.Geometrization.StrainersOnCircleProduct.squared_product_distance
#print axioms RicciFlow.Geometrization.StrainersOnCircleProduct.cut_segment_minimizes
#print axioms RicciFlow.Geometrization.StrainersOnCircleProduct.two_distinct_shortest_paths
#print axioms RicciFlow.Geometrization.StrainersOnCircleProduct.opposite_arclength
#print axioms RicciFlow.Geometrization.StrainersOnCircleProduct.antipodal_distance_not_differentiable
#print axioms RicciFlow.Geometrization.StrainersOnCircleProduct.squared_distance_average
#print axioms RicciFlow.Geometrization.StrainersOnCircleProduct.radial_eq_rms
#print axioms RicciFlow.Geometrization.StrainersOnCircleProduct.rms_close_to_single_reference
#print axioms RicciFlow.Geometrization.StrainersOnCircleProduct.smooth_distance_rows
#print axioms RicciFlow.Geometrization.StrainersOnCircleProduct.labels_submersion
#print axioms RicciFlow.Geometrization.StrainersOnCircleProduct.equal_labels_iff_horizontal_equal
#print axioms RicciFlow.Geometrization.StrainersOnCircleProduct.product_level_is_whole_circle
