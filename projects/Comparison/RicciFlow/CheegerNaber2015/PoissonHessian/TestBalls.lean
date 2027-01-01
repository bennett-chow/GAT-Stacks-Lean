/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.ComparisonOscillation
import RicciFlow.CheegerNaber2015.PoissonHessian.GradientEstimate

/-! # Original-ball hypotheses and geometry of the Euclidean test regions -/

noncomputable section
open Manifold Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PoissonHessian
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.L2

variable {n : ℕ}
local notation "Xn" => Coordinates n

theorem test_radius_le {a : Xn} {s d : ℝ} (hn : 0 < n) (hs : 0 ≤ s)
    (h : closedBall a s ⊆ ball 0 d) : s ≤ 2*d := by
  let e : Xn := EuclideanSpace.single ⟨0,hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let x := s • e + a
  have hx : ‖x-a‖ = s := by simp [x,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,he]
  have hxU := mem_ball_zero_iff.mp (h (mem_closedBall_iff_norm.mpr hx.le))
  have ha := mem_ball_zero_iff.mp (h (mem_closedBall_self hs))
  linarith only [norm_sub_le x a,hx,hxU,ha]

def coordinateTestRadius (t R L : ℝ) := (t*R) / (100*(1+L))

theorem coordinateTestRadius_pos {t R L : ℝ} (ht : 0 < t) (hR : 0 < R) (hL : 0 ≤ L) :
    0 < coordinateTestRadius t R L := by unfold coordinateTestRadius; positivity

theorem coordinateTestRadius_bounds {t R L : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hR : 0 < R) (hR1 : R ≤ 1) (hL : 0 ≤ L) :
    let r := coordinateTestRadius t R L
    12*r ≤ t*R ∧ 6*r ≤ 1 / 2 ∧ L*(6*r) ≤ 1 / 4 := by
  let r := coordinateTestRadius t R L
  have hr : 0 < r := coordinateTestRadius_pos ht hR hL
  have h1 := (mul_le_of_le_one_left hR.le ht1).trans hR1
  have he : r*(100*(1+L)) = t*R := by dsimp [r,coordinateTestRadius]; field_simp
  change 12*r ≤ t*R ∧ 6*r ≤ 1 / 2 ∧ L*(6*r) ≤ 1 / 4
  constructor
  · nlinarith only [he,mul_nonneg hr.le hL,hr.le]
  · constructor <;> nlinarith only [he,h1,mul_nonneg hr.le hL,hr.le]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] {g : SmoothRiemannianMetric (𝓡 n) M}

structure LocalPoissonControl (g : SmoothRiemannianMetric (𝓡 n) M) (o : M) (f : M → ℝ)
    (R G : ℝ) : Prop where
  size : ∀ z, |f z| ≤ 1
  laplace : ∀ z ∈ riemannianBallOf g o 1, |laplacian (LeviCivita g) g f z| ≤ 1
  gradient : ∀ z ∈ riemannianBallOf g o 1, Real.sqrt (normGradSqFun g f z) ≤ G
  lipschitz : ∀ x ∈ riemannianBallOf g o 1, ∀ y ∈ riemannianBallOf g o 1,
    |f x - f y| ≤ G * (riemannianEDistOf g x y).toReal
  exterior : ∀ x ∈ riemannianBallOf g o 1, ∃ y, 12*R ≤ (riemannianEDistOf g x y).toReal

omit [T2Space M] [SigmaCompactSpace M] in
theorem inner_chart_image_mem {m L R : ℝ} {o : M} {φ : OpenPartialHomeomorph Xn M}
    (h : IsEllipticChart g m L o 1 φ) {a : Xn} (ha : ‖a‖ < R) (hR : R ≤ 1)
    (hLR : L * R ≤ 1 / 4) : φ a ∈ riemannianBallOf g o (1 / 2) := by
  apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g _ _)).mpr
  rw [← h.chart.center]
  have H := chart_edist_toReal_le h (mem_ball_self (by norm_num : (0:ℝ)<1))
    (mem_ball_zero_iff.mpr (ha.trans_le hR))
  rw [zero_sub,norm_neg] at H
  linarith [mul_le_mul_of_nonneg_left ha.le h.ellipticity.upper_nonneg]

omit [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem ball_subset_unit_of_inner_center {o x : M} {R : ℝ}
    (hx : x ∈ riemannianBallOf g o (1 / 2)) (hR : R ≤ 1 / 2) :
    riemannianBallOf g x R ⊆ riemannianBallOf g o 1 := by
  intro z hz
  have h := ENNReal.add_lt_add (show riemannianEDistOf g o x < _ from hx)
    (show riemannianEDistOf g x z < _ from hz)
  apply (riemannianEDistOf_triangle g o x z).trans_lt (h.trans_le ?_)
  exact (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hR)).trans_eq (by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

omit [T2Space M] [SigmaCompactSpace M] in
theorem chart_test_mem_quarter {m L t r s : ℝ} {o : M} {φ : OpenPartialHomeomorph Xn M}
    (h : IsEllipticChart g m L o 1 φ) {a x : Xn} (ha : a ∈ ball 0 1) (hx : x ∈ ball 0 1)
    (hxs : x ∈ ball a s) (hr : 0 < r) (hs : s ≤ t * r) (htL : L * t ≤ 1 / 4) :
    φ x ∈ riemannianClosedBallOf g (φ a) (r/4) := by
  apply (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top g _ _) (by positivity)).mpr
  have H := chart_edist_toReal_le h ha hx
  rw [norm_sub_rev a x] at H
  apply H.trans
  have H' := mul_le_mul_of_nonneg_left ((mem_ball_iff_norm.mp hxs).le.trans hs)
    h.ellipticity.upper_nonneg
  linarith only [H',mul_le_mul_of_nonneg_right htL hr.le]

end DifferentialGeometry.PoissonHessian
