/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.ChartEnergy
import RicciFlow.CheegerNaber2015.PoissonHessian.TestBalls
import RicciFlow.CheegerNaber2015.HarmonicRadius.MiddleBall

/-! # Uniform inner geodesic ball and exterior anchor supplied by the actual chart -/

noncomputable section
open Metric Set Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Riemannian Integral.Measure HarmonicRadius
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric (𝓡 n) M} {φ : OpenPartialHomeomorph (Coordinates n) M}
    {o : M} {m L : ℝ}
local notation "Xn" => Coordinates n

def chartAnchor (m : ℝ) := min (1/8) (m/192)

theorem chartAnchor_pos {m : ℝ} (hm : 0 < m) : 0 < chartAnchor m :=
  lt_min (by norm_num) (by positivity)

/-- Two points separated by a definite intrinsic distance produce a uniformly distant
exterior point for the variational comparison centered anywhere in the manifold. -/
theorem exterior_of_elliptic_chart (h : IsEllipticChart g m L o 1 φ) (hn : 0 < n) (x : M) :
    ∃ y : M, 12 * chartAnchor m ≤ (riemannianEDistOf g x y).toReal := by
  let e : Xn := EuclideanSpace.single ⟨0,hn⟩ (1/2)
  have he : ‖e‖ = 1/2 := by simp [e]
  have H := (h.chart.middleBall h.ellipticity).2.2 (0 : Xn) (mem_closedBall_self (by norm_num))
    e (mem_closedBall_zero_iff.mpr he.le)
  have hf := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top g _ _)) H
  have hm := h.ellipticity.lower_pos
  simp only [edist_dist,dist_eq_norm,zero_sub,norm_neg,
    he,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (by norm_num : (0:ℝ) ≤ 4) hm.le),h.chart.center] at hf
  have hsep : m/8 ≤ (riemannianEDistOf g o (φ e)).toReal := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hm] at hf
    linarith
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨riemannianEDistOf_ne_top g o x,riemannianEDistOf_ne_top g x (φ e)⟩)
    (riemannianEDistOf_triangle g o x (φ e))
  rw [ENNReal.toReal_add (riemannianEDistOf_ne_top g o x) (riemannianEDistOf_ne_top g x (φ e)),
    riemannianEDistOf_comm g o x] at ht
  by_cases hx : 12*chartAnchor m ≤ (riemannianEDistOf g x o).toReal
  · exact ⟨o,hx⟩
  · refine ⟨φ e,?_⟩
    have ha : chartAnchor m ≤ m/192 := min_le_right ..
    linarith

def chartInteriorRadius (m r : ℝ) := min m 1 * r

theorem chartInteriorRadius_pos {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    0 < chartInteriorRadius m r := mul_pos (lt_min hm zero_lt_one) hr

omit [ConnectedSpace M] in
theorem inner_ball_subset_chart_image (h : IsEllipticChart g m L o 1 φ) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) :
    riemannianBallOf g o (chartInteriorRadius m r) ⊆ φ '' ball 0 r := by
  intro y hy
  apply (h.chart.mem_image_and_edist_symm_of_edist_lt h.ellipticity 0 hr (by simpa using hr1) ?_).1
  rw [h.chart.center]
  exact (show riemannianEDistOf g o y < _ from hy).trans_le (ENNReal.ofReal_le_ofReal (by
    change min m 1 * r ≤ r*m
    rw [mul_comm r]
    exact mul_le_mul_of_nonneg_right (min_le_left ..) hr.le))

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A Euclidean subball of explicit relative size lies in the geodesic ball. Its chart
Jacobian gives a genuine Riemannian-volume lower bound there. -/
theorem coordinate_volume_le_inner_ball (h : IsEllipticChart g m L o 1 φ)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    volume (ball (0 : Xn) r) ≤ ENNReal.ofReal (((2*(1+L))/(min m 1*m))^n) *
      riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g o (chartInteriorRadius m r)) := by
  let k := min m 1
  let d := k/(2*(1+L))
  let s := d*r
  have hm := h.ellipticity.lower_pos
  have hL := h.ellipticity.upper_nonneg
  have hk : 0 < k := lt_min hm zero_lt_one
  have hk1 : k ≤ 1 := min_le_right ..
  have hd : 0 < d := div_pos hk (by positivity)
  have hd1 : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hs : 0 < s := mul_pos hd hr
  have hsr : s ≤ r := mul_le_of_le_one_left hr.le hd1
  have hsub := ball_subset_ball (x := (0 : Xn)) (hsr.trans hr1)
  have him : φ '' ball 0 s ⊆ riemannianBallOf g o (chartInteriorRadius m r) := by
    rintro _ ⟨z,hz,rfl⟩
    apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g _ _)).mpr
    rw [← h.chart.center]
    have H := chart_edist_toReal_le h (mem_ball_self (by norm_num : (0:ℝ)<1)) (hsub hz)
    rw [zero_sub,norm_neg] at H
    apply H.trans_lt
    have hz' := (mem_ball_zero_iff.mp hz).le
    have Hd : d*(2*(1+L)) = k := div_mul_cancel₀ _ (by positivity)
    change L * ‖z‖ < k*r
    have HH := mul_le_mul_of_nonneg_left hz' hL
    change L*‖z‖ ≤ L*(d*r) at HH
    nlinarith only [HH, congrArg (fun b : ℝ => b*r) Hd, mul_pos hd hr,
      mul_nonneg (mul_nonneg hL hd.le) hr.le]
  have hme := (chart_lintegral_bounds h.ellipticity isOpen_ball isOpen_ball.measurableSet hsub
    (h.chart.smooth.of_le (by simp)) (φ.injOn.mono (hsub.trans h.chart.source_subset))
    (fun _ => (1:ℝ≥0∞)) aemeasurable_const).1
  simp only [setLIntegral_const,one_mul] at hme
  have HH := hme.trans (measure_mono him)
  let C := ((2*(1+L))/(k*m))^n
  have hC : 0 ≤ C := pow_nonneg (div_nonneg (by positivity) (mul_nonneg hk.le hm.le)) _
  apply (le_of_eq ?_).trans (mul_le_mul' (le_rfl (a := ENNReal.ofReal C)) HH)
  rw [Measure.addHaar_ball_of_pos volume _ hr,Measure.addHaar_ball_of_pos volume _ hs,
    finrank_euclideanSpace_fin,← mul_assoc,← mul_assoc,
    ← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hm.le n))]
  congr 2
  dsimp only [C,s,d]
  rw [← mul_pow,← mul_pow]
  congr 1
  field_simp

end DifferentialGeometry.PoissonHessian
