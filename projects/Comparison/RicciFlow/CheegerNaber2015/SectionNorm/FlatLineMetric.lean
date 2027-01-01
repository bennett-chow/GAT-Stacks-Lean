import RicciFlow.CheegerNaber2015.SectionNorm.FlatLine
import RicciFlow.CheegerNaber2015.Splitting.Euclidean
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import DifferentialGeometry.Geometry.Connection.Laplacian.Trivial
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models

/-! Geometric realization of the counterexample to journal (3.10) on the flat line. -/

noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.CheegerNaber2015
open Geometry.Operator Geometry.Connection Integral.Measure

private lemma flat_line_ball (r : ℝ) (hr : 0 < r) :
    riemannianBallOf (euclideanMetric (E := ℝ)) 0 r = Ioo (-r) r := by
  rw [show Ioo (-r) r = Metric.ball 0 r by simp only [Real.ball_eq_Ioo, zero_sub, zero_add]]
  ext x
  change riemannianEDistOf (Geometry.standardEuclideanMetric ℝ) 0 x <
    ENNReal.ofReal r ↔ dist x 0 < r
  rw [Geometry.riemannianEDistOf_standardEuclideanMetric, edist_dist,
    ENNReal.ofReal_lt_ofReal_iff hr, dist_comm]

/-- On the Euclidean line the intrinsic scalar Laplacian of a smooth function
is its ordinary second derivative. -/
theorem laplacian_flat_line_eq_deriv_deriv {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (x : ℝ) :
    laplacian (LeviCivita (euclideanMetric (E := ℝ))) euclideanMetric w x =
      deriv (deriv w) x := by
  let g := euclideanMetric (E := ℝ)
  have hg : gradientFun g id x = (1 : ℝ) := by
    have hh := inner_gradientFun g id x (1 : ℝ)
    change @inner ℝ ℝ _ (gradientFun g id x) 1 = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id x 1 at hh
    rw [mfderiv_id] at hh
    let z : ℝ := gradientFun g id x
    change (1 : ℝ) * z = 1 at hh
    change z = (1 : ℝ)
    simpa only [one_mul] using hh
  have horth : Orthonormal ℝ (fun _ : Fin 1 => (1 : ℝ)) := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [Subsingleton.elim i j, ite_true, real_inner_self_eq_norm_sq, norm_one, one_pow]
  have hsplit := isComponentSplittingOnBall_euclidean_orthonormal horth x
    (r := 1) (ε := 1) (by norm_num) (by norm_num)
  have hcoord : inner ℝ (1 : ℝ) = id := funext fun t => by change t * 1 = t; ring
  have hzero : laplacian (LeviCivita g) g id x = 0 := by
    rw [← hcoord]
    apply hsplit.harmonic 0
    change riemannianEDistOf g x x < ENNReal.ofReal 1
    rw [riemannianEDistOf_self]
    norm_num
  have hcomp := laplacian_comp (LeviCivita g) g (f := id) (x := x)
    (hw.differentiable (by simp)) ((contDiff_infty_iff_deriv.mp hw).2.differentiable (by simp) x)
    (fun y => (contMDiff_id (I := 𝓘(ℝ, ℝ)) (n := ∞)).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt g (contMDiff_id.contMDiffAt (x := x))).mdifferentiableAt (by simp))
  rw [hzero, hg] at hcomp
  change laplacian (LeviCivita g) g w x = deriv w x * 0 + deriv (deriv w) x * (1 * 1) at hcomp
  simpa only [mul_zero, zero_add, mul_one] using hcomp

/-- On actual concentric Riemannian balls of the Euclidean line, the full signed
mass inequality of journal (3.10), including its infimum over constants, fails
for positive smooth sections of the trivial metric line bundle. -/
theorem exists_flat_line_counterexample_to_normalized_mass (C : ℝ) (hC : 0 ≤ C) :
    let g := euclideanMetric (E := ℝ)
    let μ := riemannianVolumeMeasure 𝓘(ℝ, ℝ) ℝ g
    let A := riemannianBallOf g 0 1
    let B := riemannianBallOf g 0 (3 / 2)
    RiemannianMetricComplete g ∧
      (∀ x (v : TangentSpace 𝓘(ℝ, ℝ) x), Geometry.Curvature.ricciTensor g x v v = 0) ∧
      ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ x, 0 < w x) ∧
      C * (⨅ c : ℝ, (∫ x in B, |‖w x‖ - c| ∂μ) / μ.real B) -
        2 * ((∫ x in B, min 0 (inner ℝ (rawBundleConnLap g
          (CovariantDerivative.trivial 𝓘(ℝ, ℝ) ℝ ℝ) w x) (w x) / ‖w x‖) ∂μ) / μ.real B) <
        (∫ x in A, |laplacian (LeviCivita g) g (fun y => ‖w y‖) x| ∂μ) / μ.real A := by
  intro g μ A B
  obtain ⟨w, hw, hw0, hbad⟩ := exists_positive_smooth_violating_section_norm_mass C hC
  refine ⟨euclideanMetric_complete, fun x v => Geometry.euclideanMetric_ricciTensor x v v,
    w, hw, hw0, ?_⟩
  have hnorm (x : ℝ) : ‖w x‖ = w x := abs_of_pos (hw0 x)
  have hL (x : ℝ) : laplacian (LeviCivita g) g w x = deriv (deriv w) x :=
    laplacian_flat_line_eq_deriv_deriv hw x
  have hforce (x : ℝ) : inner ℝ (rawBundleConnLap g (CovariantDerivative.trivial 𝓘(ℝ, ℝ) ℝ ℝ)
      w x) (w x) / ‖w x‖ = deriv (deriv w) x := by
    rw [rawBundleConnLap_trivial_eq_laplacian g (hw.contMDiff.contMDiffAt.of_le (by norm_num)),
      hL, hnorm]
    change w x * deriv (deriv w) x / w x = _
    field_simp [(hw0 x).ne']
  let osc := fun c : ℝ => (∫ x in B, |‖w x‖ - c| ∂μ) / μ.real B
  have hbelow : BddBelow (range osc) := ⟨0, fun _ ⟨c, hc⟩ => hc ▸
    div_nonneg (integral_nonneg fun _ => abs_nonneg _) measureReal_nonneg⟩
  apply lt_of_le_of_lt (sub_le_sub_right (mul_le_mul_of_nonneg_left (ciInf_le hbelow 2) hC) _)
  dsimp only [osc]
  simp_rw [hforce]
  simp only [hnorm, hL]
  have hA : A = Ioo (-1) 1 := flat_line_ball _ (by norm_num)
  have hB : B = Ioo (-3 / 2) (3 / 2) := by
    simpa only [neg_div] using flat_line_ball (3 / 2) (by norm_num)
  dsimp only [μ, g]
  rw [riemannianVolumeMeasure_euclideanMetric, hA, hB, Real.volume_real_Ioo_of_le (by norm_num),
    Real.volume_real_Ioo_of_le (by norm_num)]
  simp only [intervalIntegral.integral_of_le (show (-3 / 2 : ℝ) ≤ 3 / 2 by norm_num),
    intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num), integral_Ioc_eq_integral_Ioo]
    at hbad
  convert hbad using 1 <;> norm_num

end DifferentialGeometry.CheegerNaber2015
