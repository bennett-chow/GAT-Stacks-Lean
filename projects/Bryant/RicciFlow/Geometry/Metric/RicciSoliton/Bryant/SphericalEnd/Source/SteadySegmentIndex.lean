/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Variation.RicciIntegral
import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.Normalization

/-!
# Mean potential on a minimizing segment

With the outward convention `Ric = Hess f`, the summed fixed-endpoint index
inequality controls the mean of the potential by its midpoint value. We use
Qin's Sobolev index inequality and its piecewise linear trapezoid with a single
maximum. Integration by parts on the two halves retains the midpoint term.
-/

open Set MeasureTheory Manifold
open scoped Interval ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
noncomputable section
namespace BryantBlueprint.SphericalEnd

private theorem integral_affine_square_deriv2 {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {u : ℝ → ℝ} {a : ℝ} (hu : ∀ t, HasDerivAt u a t) (l r : ℝ) :
    (∫ t in l..r, u t ^ 2 * deriv (deriv F) t) -
        (2 * a ^ 2) * (∫ t in l..r, F t) =
      (u r ^ 2 * deriv F r - 2 * a * u r * F r) -
        (u l ^ 2 * deriv F l - 2 * a * u l * F l) := by
  have hdF := (contDiff_infty_iff_deriv.mp hF).2
  have hddF := (contDiff_infty_iff_deriv.mp hdF).2
  have hcu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hD (t : ℝ) : HasDerivAt (fun z => u z ^ 2 * deriv F z - 2 * a * u z * F z)
      (u t ^ 2 * deriv (deriv F) t - 2 * a ^ 2 * F t) t := by
    convert! ((((hu t).pow 2).mul (hdF.differentiable (by simp) t).hasDerivAt).sub
      (((hu t).const_mul (2 * a)).mul (hF.differentiable (by simp) t).hasDerivAt)) using 1
    simp only [Pi.pow_apply]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l) (b := r) (fun t _ => hD t)
    ((((hcu.pow 2).mul hddF.continuous).sub
      (continuous_const.mul hF.continuous)).intervalIntegrable l r)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (f := fun t => u t ^ 2 * deriv (deriv F) t) (g := fun t => 2 * a ^ 2 * F t)
    (((hcu.pow 2).mul hddF.continuous).intervalIntegrable l r)
    ((continuous_const.mul hF.continuous).intervalIntegrable l r)]
  exact h

private theorem integral_tent_square_deriv2 {R : ℝ} (hR : 0 < R)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    (∫ t in 0..2 * R, (timeH1.trapezoid (2 * R) R).toFun t ^ 2 * deriv (deriv F) t) =
      (2 / R ^ 2) * (∫ t in 0..2 * R, F t) - (4 / R) * F R := by
  let q := timeH1.trapezoid (2 * R) R
  have hl := integral_affine_square_deriv2 hF (fun t : ℝ => (hasDerivAt_id t).div_const R) 0 R
  have hdr (t : ℝ) : HasDerivAt (fun z => (2 * R - z) / R) (-1 / R) t := by
    convert! (((hasDerivAt_const t (2 * R)).sub (hasDerivAt_id t)).div_const R) using 1
    simp
  have hr := integral_affine_square_deriv2 hF hdr R (2 * R)
  have hn : 2 * R - R = R := by ring
  simp only [id_eq, zero_div, div_self hR.ne', zero_pow (by decide : 2 ≠ 0),
    one_pow, one_mul, mul_one, mul_zero, zero_mul, sub_zero, hn, sub_self, zero_sub] at hl hr
  have hddF := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hF).2).2
  have hi : ContinuousOn (fun t => q.toFun t ^ 2 * deriv (deriv F) t) (Icc 0 (2 * R)) :=
    (q.continuousOn_toFun.pow 2).mul hddF.continuous.continuousOn
  have hsubL : Icc 0 R ⊆ Icc 0 (2 * R) := Icc_subset_Icc_right (by linarith)
  have hsubR : Icc R (2 * R) ⊆ Icc 0 (2 * R) := Icc_subset_Icc_left hR.le
  have hlR : R ≤ 2 * R := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hi.mono hsubL).intervalIntegrable_of_Icc hR.le)
    ((hi.mono hsubR).intervalIntegrable_of_Icc hlR)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF.continuous.intervalIntegrable 0 R)
    (hF.continuous.intervalIntegrable R (2 * R))]
  have heL : (∫ t in 0..R, q.toFun t ^ 2 * deriv (deriv F) t) =
      ∫ t in 0..R, (t / R) ^ 2 * deriv (deriv F) t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hR.le] at ht
    dsimp only [q]
    rw [timeH1.trapezoid_toFun_left hR le_rfl ht]
  have heR : (∫ t in R..2 * R, q.toFun t ^ 2 * deriv (deriv F) t) =
      ∫ t in R..2 * R, ((2 * R - t) / R) ^ 2 * deriv (deriv F) t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hlR] at ht
    dsimp only [q]
    rw [timeH1.trapezoid_toFun_right (t := t) hR le_rfl (by simpa only [hn] using ht)]
  rw [heL, heR]
  rw [sub_eq_iff_eq_add.mp hl, sub_eq_iff_eq_add.mp hr]
  ring

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T2Space M]

/-- On a minimizing unit-speed segment of length `2 * R`, the mean of the outward
steady potential is at most its midpoint value plus `(4 − 1) / 2`. -/
theorem steady_segment_integral_le (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (hs : gradientRicciSoliton g (-f) 0) {R : ℝ} (hR : 0 < R) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ) (hgeo : IsGeodesicOn g γ (Icc 0 (2 * R)))
    (hmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I₄ 1 η (Icc 0 (2 * R)) →
      η 0 = γ 0 → η (2 * R) = γ (2 * R) →
      arcLength g γ 0 (2 * R) ≤ arcLength g η 0 (2 * R))
    (hunit : ∀ t ∈ Icc 0 (2 * R), g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I₄ γ t 1)
      (mfderiv 𝓘(ℝ, ℝ) I₄ γ t 1) = 1) :
    (∫ t in 0..2 * R, f (γ t)) ≤ (2 * R) * (f (γ R) + 3 / 2) := by
  let q := timeH1.trapezoid (2 * R) R
  have h0 : q.toFun 0 = 0 := by
    rw [timeH1.trapezoid_toFun_left hR le_rfl ⟨le_rfl, hR.le⟩, zero_div]
  have hend : q.toFun (2 * R) = 0 := by
    rw [timeH1.trapezoid_toFun_right hR le_rfl ⟨sub_le_self _ hR.le, le_rfl⟩,
      sub_self, zero_div]
  have h := integral_sq_mul_ricciTensor_le g γ (by positivity) hγ hgeo hunit hmin q h0 hend
  have he : ((-f : C^∞⟮I₄, M; ℝ⟯) : M → ℝ) = (-1 : ℝ) • (f : M → ℝ) := by
    funext y
    simp
  have hess (x : M) (v : TangentSpace I₄ x) : hessFun g f x v v = ricciTensor g x v v := by
    have ha := hs x v v
    rw [he, hessFun_smul] at ha
    change _ + (-1 : ℝ) * hessFun g f x v v = _ at ha
    linarith
  let F := (f : M → ℝ) ∘ γ
  have hF : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.mp (f.contMDiff.comp hγ)
  have hlen : (0 : ℝ) ≤ 2 * R := by positivity
  have hEq := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := 2 * R) (fun t ht =>
    congrArg (fun x : ℝ => q.toFun t ^ 2 * x)
      ((deriv2_comp_geo_at g f.contMDiff hγ (hgeo t (by rwa [uIcc_of_le hlen] at ht))).trans
        (hess _ _)))
  change (∫ t in 0..2 * R, q.toFun t ^ 2 * deriv (deriv F) t) = _ at hEq
  rw [← hEq, integral_tent_square_deriv2 hR hF,
    show ‖q.deriv‖ ^ 2 = 2 / R from timeH1.norm_deriv_trapezoid_sq hR le_rfl] at h
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat] at h
  change (∫ t in 0..2 * R, F t) ≤ (2 * R) * (F R + 3 / 2)
  field_simp [hR.ne'] at h
  nlinarith

end BryantBlueprint.SphericalEnd
