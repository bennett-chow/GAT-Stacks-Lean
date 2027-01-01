/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.MixedLocalMassBound
import RicciFlow.Analysis.Complex.CoordinateLogMass
import DifferentialGeometry.Analysis.Calculus.SmoothMax
import DifferentialGeometry.Analysis.Convex.Differentiability
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
Local singular coordinate-log mass from actual bounded smooth psh potentials.
Complex dimension n+2 matches the accepted coordinate-log volume supplier.
-/
noncomputable section
open Set MeasureTheory Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.MixedMass
open DifferentialGeometry.ComplexDifferential.MixedLocalMass
open DifferentialGeometry.ComplexDifferential.DivisorNormal
namespace DifferentialGeometry.ComplexDifferential.MixedLogMass

/-- An intermediate geometry-only radius. -/
def middle (r R : ℝ) : ℝ := (r + R) / 2

/-- The fixed positive quadratic coefficient; positivity is proved for 0<r<R. -/
def coefficient (r R : ℝ) : ℝ := 4 / (middle r R ^ 2 - r ^ 2)

/-- Equals minus two at radius r and two at the intermediate radius. -/
def reference (d : ℕ) (r R : ℝ) (x : Model d) : ℝ :=
  coefficient r R * (‖x‖ ^ 2 - r ^ 2) - 2

/-- Literal existing smooth maximum, patched where it already equals the reference. -/
def extension {d : ℕ} (r R : ℝ) (u : Model d → ℝ) (x : Model d) : ℝ :=
  if ‖x‖ < R then Real.smoothMax (1 / 2) (u x) (reference d r R x)
  else reference d r R x

/-- An actual cutoff chosen before every potential. -/
def cutoff (d : ℕ) (r R : ℝ) (hr : 0 < r) (hR : r < R) :
    ContDiffBump (0 : Model d) where
  rIn := middle r R
  rOut := R
  rIn_pos := by dsimp [middle]; linarith
  rIn_lt_rOut := by dsimp [middle]; linarith

/-- The existing regularized negative logarithm, not its positive-sign counterpart. -/
def ell (n : ℕ) (ε : ℝ) : Model (n + 2) → ℝ :=
  logPotential (coordinate n) (fun _ => 0) ε

/-- Literal distinct-factor mass on the original Euclidean model. -/
def density {n : ℕ} (u : Fin (n + 2) → Model (n + 2) → ℝ) : Model (n + 2) → ℝ :=
  mixedMass (n := n + 1) (fun i => ddC (u i))

/-- Explicit reference mass; no potential or target mixed-mass bound occurs here. -/
def bound (n : ℕ) (r R : ℝ) (hr : 0 < r) (hR : r < R) : ℝ :=
  ((n + 2).factorial : ℝ) * (2 * coefficient r R) ^ (n + 2) *
    (1 + ∫ x : Model (n + 2), cutoff (n + 2) r R hr hR x * CoordinateLog.rawLog n x)

/-- The missing native psh localization is a produced conclusion, not a supplied extension. -/
def LocalizationContract : Prop :=
  ∀ (d : ℕ) (r R : ℝ), 0 < r → r < R →
    0 < coefficient r R ∧
    (∀ x : Model d, ddC (reference d r R) x =
      (2 * coefficient r R) • omega d) ∧
    ∀ (Ω : Set (Model d)), IsOpen Ω → Metric.closedBall 0 R ⊆ Ω →
    ∀ u : Model d → ℝ, ContDiffOn ℝ ∞ u Ω → IsPSHOn u Ω →
      (∀ x ∈ Metric.closedBall 0 R, |u x| ≤ 1) →
      ContDiff ℝ ∞ (extension r R u) ∧ IsPSHOn (extension r R u) univ ∧
      HasCompactSupport (extension r R u - reference d r R) ∧
      tsupport (extension r R u - reference d r R) ⊆ Metric.ball 0 (middle r R) ∧
      (∀ x, 0 ≤ extension r R u x - reference d r R x) ∧
      (∀ x ∈ Metric.closedBall 0 r,
        extension r R u x = u x ∧ ddC (extension r R u) x = ddC u x)

/-- Compact transfer with the anti-psh logarithm has its true nonpositive sign.
No weighted integral, desired inequality or field extension is a hypothesis. -/
def CompactComparisonContract : Prop :=
  ∀ (n : ℕ) (T : Model (n + 2) → RealForm (n + 2) (2 * (n + 1))),
    ContDiff ℝ ∞ T → (∀ x, _root_.extDeriv T x = 0) →
    (∀ x, (T x).compContinuousLinearMap (complexJ (n + 2)) = T x) →
    (∀ x, PositiveWeight (T x)) →
    ∀ φ : Model (n + 2) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → ∀ ε : ℝ, 0 < ε →
      Integrable (fun x => ell n ε x * weightedTrace (T x) (ddC φ x)) volume ∧
      Integrable (fun x => φ x * weightedTrace (T x) (ddC (ell n ε) x)) volume ∧
      (∫ x, ell n ε x * weightedTrace (T x) (ddC φ x) ∂volume) =
        ∫ x, φ x * weightedTrace (T x) (ddC (ell n ε) x) ∂volume ∧
      (∫ x, ell n ε x * weightedTrace (T x) (ddC φ x) ∂volume) ≤ 0

/-- The geometry-only reference gives uniform actual singular and regularized masses.
Every potential may vary through a rank drop; no C2 or target-mass bound is assumed. -/
def WeightedMassContract : Prop :=
  ∀ (n : ℕ) (r R : ℝ) (hr : 0 < r) (hR : r < R), R ≤ 1 / 2 →
    let χ := cutoff (n + 2) r R hr hR
    let C := bound n r R hr hR
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    tsupport χ = Metric.closedBall (0 : Model (n + 2)) R ∧
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
    (∀ x ∈ Metric.closedBall 0 (middle r R), χ x = 1) ∧
    Integrable (fun x => χ x * CoordinateLog.rawLog n x) volume ∧ 0 < C ∧
    (volume : Measure (Model (n + 2))) {x | coordinate n x = 0} = 0 ∧
    ∀ (Ω : Set (Model (n + 2))), IsOpen Ω → Metric.closedBall 0 R ⊆ Ω →
    ∀ (u : Fin (n + 2) → Model (n + 2) → ℝ) (A : Fin (n + 2) → ℝ),
      (∀ i, ContDiffOn ℝ ∞ (u i) Ω) →
      (∀ i, IsPSHOn (u i) Ω) → (∀ i, 0 ≤ A i) →
      (∀ i x, x ∈ Metric.closedBall 0 R → |u i x| ≤ A i) →
      (∀ x ∈ Metric.ball 0 r, 0 ≤ density u x) ∧
      IntegrableOn (fun x => CoordinateLog.rawLog n x * density u x)
        (Metric.ball 0 r) volume ∧
      0 ≤ (∫ x in Metric.ball 0 r, CoordinateLog.rawLog n x * density u x ∂volume) ∧
      (∫ x in Metric.ball 0 r, CoordinateLog.rawLog n x * density u x ∂volume) ≤
        C * ∏ i, A i ∧
      (∀ ε ∈ Ioc (0 : ℝ) (1 / 4),
        IntegrableOn (fun x => ell n ε x * density u x) (Metric.ball 0 r) volume ∧
        0 ≤ (∫ x in Metric.ball 0 r, ell n ε x * density u x ∂volume) ∧
        (∫ x in Metric.ball 0 r, ell n ε x * density u x ∂volume) ≤ C * ∏ i, A i) ∧
      Tendsto (fun ε : ℝ => ∫ x in Metric.ball 0 r,
        |(ell n ε x - CoordinateLog.rawLog n x) * density u x| ∂volume)
        (𝓝[Ioc (0 : ℝ) (1 / 4)] 0) (𝓝 0) ∧
      (∀ w : Model (n + 2) → ℝ,
        w =ᵐ[volume.restrict (Metric.ball 0 r)] CoordinateLog.rawLog n →
        IntegrableOn (fun x => w x * density u x) (Metric.ball 0 r) volume ∧
        (∫ x in Metric.ball 0 r, w x * density u x ∂volume) =
          ∫ x in Metric.ball 0 r, CoordinateLog.rawLog n x * density u x ∂volume)

/-- Complete proposed local logarithmic weighted-mass producer. -/
def FullContract : Prop := LocalizationContract ∧ CompactComparisonContract ∧ WeightedMassContract

end DifferentialGeometry.ComplexDifferential.MixedLogMass

namespace DifferentialGeometry.ComplexDifferential.MixedLogMass

variable {d : ℕ}

/-- The intermediate radius lies strictly between the given radii. -/
theorem middle_between {r R : ℝ} (h : r < R) : r < middle r R ∧ middle r R < R := by
  dsimp [middle]
  constructor <;> linarith

/-- The fixed localization coefficient is positive. -/
theorem coefficient_pos {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    0 < coefficient r R := by
  have h := (middle_between hR).1
  dsimp [coefficient]
  apply div_pos (by norm_num)
  nlinarith

/-- The reference potential is smooth in the original real Euclidean topology. -/
theorem contDiff_reference (r R : ℝ) : ContDiff ℝ ∞ (reference d r R) := by
  exact (contDiff_const.mul ((contDiff_id.norm_sq ℝ).sub contDiff_const)).sub contDiff_const

private theorem hessian_eval {f : Model d → ℝ} {x : Model d}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (v w : Model d) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fun y => fderiv ℝ f y w) x v := by
  rw [fderiv_clm_apply hf (differentiableAt_const w)]
  simp

private theorem hasFDerivAt_direction {f : Model d → ℝ} {x : Model d}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (w : Model d) :
    HasFDerivAt (fun y => fderiv ℝ f y w) (fderiv ℝ (fderiv ℝ f) x |>.flip w) x := by
  simpa using hf.hasFDerivAt.clm_apply (hasFDerivAt_const w x)

private theorem hessian_scalar_comp {Ω : Set (Model d)} {f : Model d → ℝ}
    {F : ℝ → ℝ} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hF : ContDiff ℝ ∞ F) {x : Model d} (hx : x ∈ Ω) (v w : Model d) :
    fderiv ℝ (fderiv ℝ (fun y => F (f y))) x v w =
      deriv F (f x) * fderiv ℝ (fderiv ℝ f) x v w +
      deriv (deriv F) (f x) * fderiv ℝ f x v * fderiv ℝ f x w := by
  have hfx := hf.contDiffAt (hΩ.mem_nhds hx)
  have hdf := (hfx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hDF : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  have hEq : (fun y => fderiv ℝ (fun z => F (f z)) y w) =ᶠ[𝓝 x]
      (fun y => deriv F (f y) * fderiv ℝ f y w) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have hh := ((hF.differentiable (by simp) (f y)).hasDerivAt.comp_hasFDerivAt y
      ((hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt).fderiv
    simpa [Function.comp_def] using congrArg (fun D : Model d →L[ℝ] ℝ => D w) hh
  have hcomp : ContDiffAt ℝ ∞ (fun y => F (f y)) x := hF.contDiffAt.comp x hfx
  rw [hessian_eval ((hcomp.fderiv_right (m := ∞)
    (by simp)).differentiableAt (by simp)) v w, hEq.fderiv_eq]
  have hh := (((hDF.differentiable (by simp) (f x)).hasDerivAt.comp_hasFDerivAt x
    (hfx.differentiableAt (by simp)).hasFDerivAt).fun_mul
      (hasFDerivAt_direction hdf w)).fderiv
  simp only [Function.comp_def] at hh
  rw [hh]
  simp
  ring

/-- The scalar second-order chain rule in the native complex diagonal normalization. -/
theorem ddC_scalar_comp_diagonal {Ω : Set (Model d)} {f : Model d → ℝ}
    {F : ℝ → ℝ} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hF : ContDiff ℝ ∞ F) {x : Model d} (hx : x ∈ Ω) (v : Model d) :
    ddC (fun y => F (f y)) x ![v,complexJ d v] =
      deriv F (f x) * ddC f x ![v,complexJ d v] +
      deriv (deriv F) (f x) *
        (fderiv ℝ f x v ^ 2 + fderiv ℝ f x (complexJ d v) ^ 2) / 2 := by
  simp only [ddC_complex_diagonal, hessian_scalar_comp hΩ hf hF hx]
  ring

private theorem ddC_sub {Ω : Set (Model d)} {u v : Model d → ℝ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    {x : Model d} (hx : x ∈ Ω) : ddC (u - v) x = ddC u x - ddC v x := by
  have he : u - v = u + (-1 : ℝ) • v := by ext y; simp [sub_eq_add_neg]
  have hv' : ContDiffOn ℝ ∞ ((-1 : ℝ) • v) Ω := hv.const_smul (-1 : ℝ)
  rw [he, ddC_add hΩ hu hv' hx, ddC_smul]
  simp [sub_eq_add_neg]

/-- The existing smooth maximum preserves actual psh diagonals on open domains. -/
theorem isPSHOn_smoothMax {Ω : Set (Model d)} {u v : Model d → ℝ} {ε : ℝ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    (hpu : IsPSHOn u Ω) (hpv : IsPSHOn v Ω) (hε : 0 < ε) :
    IsPSHOn (fun x => Real.smoothMax ε (u x) (v x)) Ω := by
  intro x hx w
  let F := Real.smoothAbs ε
  have hF : ContDiff ℝ ∞ F := Real.smoothAbs.contDiff ε
  have he : (fun x => Real.smoothMax ε (u x) (v x)) =
      (1 / 2 : ℝ) • ((u + v) + (fun x => F ((u - v) x))) := by
    ext y
    simp only [Real.smoothMax, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, F]
    ring
  have huv : ContDiffOn ℝ ∞ (u + v) Ω := hu.add hv
  have hdiff : ContDiffOn ℝ ∞ (u - v) Ω := hu.sub hv
  have hFc : ContDiffOn ℝ ∞ (fun x => F ((u - v) x)) Ω := hF.comp_contDiffOn hdiff
  rw [he, ddC_smul, ddC_add hΩ huv hFc hx, ddC_add hΩ hu hv hx]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    smul_eq_mul]
  rw [ddC_scalar_comp_diagonal hΩ hdiff hF hx,
    ddC_sub hΩ hu hv hx, ContinuousAlternatingMap.sub_apply]
  have hfirst := abs_le.mp (Real.smoothAbs.abs_deriv_le_one ε ((u - v) x))
  have hmono : Monotone (deriv F) := monotoneOn_univ.mp
    ((Real.smoothAbs.convexOn hε).monotoneOn_deriv
      (fun y _ => (hF.differentiable (by simp) y)))
  have hsecond : 0 ≤ deriv (deriv F) ((u - v) x) := hmono.deriv_nonneg
  have hs := mul_nonneg hsecond (add_nonneg
    (sq_nonneg (fderiv ℝ (u-v) x w)) (sq_nonneg (fderiv ℝ (u-v) x (complexJ d w))))
  have hp1 := mul_nonneg (show 0 ≤ 1 + deriv F ((u-v) x) by dsimp only [F]; linarith [hfirst.1])
    (hpu x hx w)
  have hp2 := mul_nonneg (show 0 ≤ 1 - deriv F ((u-v) x) by linarith [hfirst.2])
    (hpv x hx w)
  dsimp only [F] at *
  nlinarith

private theorem ddC_norm_sq_constant (x : Model d) :
    ddC (fun y : Model d => ‖y‖ ^ 2) x = (2 : ℝ) • omega d := by
  ext v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, omega, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    ddC_apply, ddC_apply, fderiv_norm_sq]
  have hh (y : Model d) : fderiv ℝ (2 • ⇑(innerSL ℝ (E := Model d))) y =
      2 • innerSL ℝ := (2 • innerSL ℝ (E := Model d)).fderiv
  rw [hh x, hh 0]
  simp only [smul_eq_mul]
  ring

/-- The fixed quadratic has its literal native Hessian form at every point. -/
theorem ddC_reference (r R : ℝ) (x : Model d) :
    ddC (reference d r R) x = (2 * coefficient r R) • omega d := by
  have he : reference d r R = coefficient r R • (fun y : Model d => ‖y‖ ^ 2) +
      (fun _ => -(coefficient r R * r ^ 2) - 2) := by
    ext y
    simp only [reference, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hq : ContDiffOn ℝ ∞ (coefficient r R • (fun y : Model d => ‖y‖ ^ 2)) univ :=
    ((contDiff_id.norm_sq ℝ).const_smul (coefficient r R)).contDiffOn
  rw [he, ddC_add isOpen_univ hq contDiffOn_const (mem_univ x), ddC_const,
    add_zero, ddC_smul, ddC_norm_sq_constant, smul_smul, mul_comm]

/-- The fixed quadratic is psh without a dimension or completeness assumption. -/
theorem isPSHOn_reference {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    IsPSHOn (reference d r R) univ := by
  intro x _ w
  rw [ddC_reference, ContinuousAlternatingMap.smul_apply, omega_diagonal, smul_eq_mul]
  exact mul_nonneg (mul_nonneg (by norm_num) (coefficient_pos hr hR).le) (sq_nonneg _)

private theorem reference_upper {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {x : Model d} (hx : ‖x‖ ≤ r) : reference d r R x ≤ -2 := by
  have hs : ‖x‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg x]
  have h := mul_nonpos_of_nonneg_of_nonpos (coefficient_pos hr hR).le (sub_nonpos.mpr hs)
  dsimp [reference]
  linarith

private theorem reference_lower {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {x : Model d} (hx : middle r R ≤ ‖x‖) : 2 ≤ reference d r R x := by
  have hm := (middle_between hR).1
  have hden : middle r R ^ 2 - r ^ 2 ≠ 0 := by nlinarith
  have hid : coefficient r R * (middle r R ^ 2 - r ^ 2) = 4 :=
    div_mul_cancel₀ 4 hden
  have hsq : middle r R ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hh := mul_nonneg (coefficient_pos hr hR).le (sub_nonneg.mpr hsq)
  dsimp [reference]
  nlinarith

private theorem smoothMax_eq_right {a b : ℝ} (h : (1 / 2 : ℝ) ≤ b - a) :
    Real.smoothMax (1 / 2) a b = b := by
  rw [Real.smoothMax.eq_max_of_le (by norm_num)]
  · exact max_eq_right (by linarith)
  · rw [abs_of_nonpos (by linarith : a-b ≤ 0)]
    linarith

private theorem smoothMax_eq_left {a b : ℝ} (h : (1 / 2 : ℝ) ≤ a - b) :
    Real.smoothMax (1 / 2) a b = a := by
  rw [Real.smoothMax.eq_max_of_le (by norm_num)]
  · exact max_eq_left (by linarith)
  · rw [abs_of_nonneg (by linarith : 0 ≤ a-b)]
    exact h

private theorem extension_reference_eventually {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {Ω : Set (Model d)} (hΩ : IsOpen Ω) (hball : Metric.closedBall 0 R ⊆ Ω)
    {u : Model d → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hb : ∀ x ∈ Metric.closedBall 0 R, |u x| ≤ 1) {x : Model d}
    (hx : middle r R ≤ ‖x‖) : extension r R u =ᶠ[𝓝 x] reference d r R := by
  by_cases hRx : ‖x‖ ≤ R
  · have hmem : x ∈ Metric.closedBall (0 : Model d) R := by simpa using hRx
    have hg : (1/2 : ℝ) < reference d r R x - u x := by
      have hq := reference_lower hr hR hx
      have hu1 := (abs_le.mp (hb x hmem)).2
      linarith
    have hc := (contDiff_reference (d := d) r R).continuous.continuousAt.sub
      (hu.contDiffAt (hΩ.mem_nhds (hball hmem))).continuousAt
    have hev : ∀ᶠ y in 𝓝 x, (1/2 : ℝ) < reference d r R y - u y :=
      hc.eventually (lt_mem_nhds hg)
    filter_upwards [hev] with y hy
    dsimp only [extension]
    split_ifs
    · exact smoothMax_eq_right hy.le
    · rfl
  · have hev : ∀ᶠ y in 𝓝 x, R < ‖y‖ :=
      continuous_norm.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hRx))
    filter_upwards [hev] with y hy
    simp only [extension, ite_eq_right (not_lt.mpr hy.le)]

/-- The produced extension differs from its quadratic by a compactly supported function. -/
theorem extension_support {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {Ω : Set (Model d)} (hΩ : IsOpen Ω) (hball : Metric.closedBall 0 R ⊆ Ω)
    {u : Model d → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hb : ∀ x ∈ Metric.closedBall 0 R, |u x| ≤ 1) :
    HasCompactSupport (extension r R u - reference d r R) ∧
    tsupport (extension r R u - reference d r R) ⊆ Metric.ball 0 (middle r R) := by
  have hs : tsupport (extension r R u - reference d r R) ⊆ Metric.ball 0 (middle r R) := by
    intro x hx
    by_contra hn
    have hnorm : middle r R ≤ ‖x‖ := by simpa using hn
    have hev := extension_reference_eventually hr hR hΩ hball hu hb hnorm
    have hz : x ∉ tsupport (extension r R u - reference d r R) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [hev] with y hy
      simpa only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] using hy
    exact hz hx
  exact ⟨(isCompact_closedBall (0 : Model d) (middle r R)).of_isClosed_subset
    (isClosed_tsupport _) (hs.trans Metric.ball_subset_closedBall), hs⟩

private theorem extension_smoothMax_eventually {r R : ℝ} {u : Model d → ℝ}
    {x : Model d} (hx : ‖x‖ < R) :
    extension r R u =ᶠ[𝓝 x] (fun y => Real.smoothMax (1/2) (u y) (reference d r R y)) := by
  have hev : ∀ᶠ y in 𝓝 x, ‖y‖ < R := continuous_norm.continuousAt.eventually (gt_mem_nhds hx)
  filter_upwards [hev] with y hy
  simp only [extension, ite_eq_left hy]

/-- Global smoothness follows from the actual agreement on the patching annulus. -/
theorem contDiff_extension {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {Ω : Set (Model d)} (hΩ : IsOpen Ω) (hball : Metric.closedBall 0 R ⊆ Ω)
    {u : Model d → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hb : ∀ x ∈ Metric.closedBall 0 R, |u x| ≤ 1) :
    ContDiff ℝ ∞ (extension r R u) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < R
  · have hmem : x ∈ Ω := hball (by simpa using hx.le)
    have hs : ContDiffAt ℝ ∞ (fun y => Real.smoothMax (1/2) (u y) (reference d r R y)) x :=
      (Real.smoothMax.contDiff (1/2)).contDiffAt.comp x
        ((hu.contDiffAt (hΩ.mem_nhds hmem)).prodMk (contDiff_reference r R).contDiffAt)
    exact hs.congr_of_eventuallyEq (extension_smoothMax_eventually hx)
  · exact (contDiff_reference r R).contDiffAt.congr_of_eventuallyEq
      (extension_reference_eventually hr hR hΩ hball hu hb
        ((middle_between hR).2.le.trans (le_of_not_gt hx)))

/-- The patched extension is genuinely psh everywhere on the original model. -/
theorem isPSHOn_extension {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {Ω : Set (Model d)} (hΩ : IsOpen Ω) (hball : Metric.closedBall 0 R ⊆ Ω)
    {u : Model d → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) (hpu : IsPSHOn u Ω)
    (hb : ∀ x ∈ Metric.closedBall 0 R, |u x| ≤ 1) :
    IsPSHOn (extension r R u) univ := by
  intro x _ w
  by_cases hx : ‖x‖ < R
  · rw [ddC_congr (extension_smoothMax_eventually hx)]
    exact isPSHOn_smoothMax hΩ hu (contDiff_reference r R).contDiffOn hpu
      (fun y _ => isPSHOn_reference hr hR y (mem_univ y)) (by norm_num) x
      (hball (by simpa using hx.le)) w
  · rw [ddC_congr (extension_reference_eventually hr hR hΩ hball hu hb
      ((middle_between hR).2.le.trans (le_of_not_gt hx)))]
    exact isPSHOn_reference hr hR x (mem_univ x) w

/-- The extension is everywhere above the fixed reference potential. -/
theorem extension_sub_reference_nonneg (r R : ℝ) (u : Model d → ℝ) (x : Model d) :
    0 ≤ extension r R u x - reference d r R x := by
  dsimp only [extension]
  split_ifs
  · exact sub_nonneg.mpr ((le_max_right _ _).trans
      (Real.smoothMax.max_le (by norm_num) _ _))
  · exact sub_nonneg.mpr le_rfl

private theorem extension_original_eventually {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {Ω : Set (Model d)} (hΩ : IsOpen Ω) (hball : Metric.closedBall 0 R ⊆ Ω)
    {u : Model d → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hb : ∀ x ∈ Metric.closedBall 0 R, |u x| ≤ 1) {x : Model d}
    (hx : x ∈ Metric.closedBall 0 r) : extension r R u =ᶠ[𝓝 x] u := by
  have hxr : ‖x‖ ≤ r := by simpa using hx
  have hxR : x ∈ Metric.closedBall (0 : Model d) R := by simpa using hxr.trans hR.le
  have hg : (1/2 : ℝ) < u x - reference d r R x := by
    have hq := reference_upper hr hR hxr
    have hu1 := (abs_le.mp (hb x hxR)).1
    linarith
  have hc := (hu.contDiffAt (hΩ.mem_nhds (hball hxR))).continuousAt.sub
    (contDiff_reference (d := d) r R).continuous.continuousAt
  have hev : ∀ᶠ y in 𝓝 x, (1/2 : ℝ) < u y - reference d r R y :=
    hc.eventually (lt_mem_nhds hg)
  filter_upwards [hev,extension_smoothMax_eventually (lt_of_le_of_lt hxr hR)] with y hy he
  rw [he]
  exact smoothMax_eq_left hy.le

/-- Actual value and Hessian agreement includes the inner boundary. -/
theorem extension_inner {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {Ω : Set (Model d)} (hΩ : IsOpen Ω) (hball : Metric.closedBall 0 R ⊆ Ω)
    {u : Model d → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hb : ∀ x ∈ Metric.closedBall 0 R, |u x| ≤ 1) {x : Model d}
    (hx : x ∈ Metric.closedBall 0 r) :
    extension r R u x = u x ∧ ddC (extension r R u) x = ddC u x := by
  have he := extension_original_eventually hr hR hΩ hball hu hb hx
  exact ⟨he.self_of_nhds, ddC_congr he⟩

/-- The full approved psh localization family. -/
theorem localization : LocalizationContract := by
  intro d r R hr hR
  refine ⟨coefficient_pos hr hR, ddC_reference r R, ?_⟩
  intro Ω hΩ hball u hu hpu hb
  exact ⟨contDiff_extension hr hR hΩ hball hu hb,
    isPSHOn_extension hr hR hΩ hball hu hpu hb,
    (extension_support hr hR hΩ hball hu hb).1,
    (extension_support hr hR hΩ hball hu hb).2,
    extension_sub_reference_nonneg r R u,
    fun _ hx => extension_inner hr hR hΩ hball hu hb hx⟩

/-- The actual negative regularized logarithm is globally smooth for positive epsilon. -/
theorem contDiff_ell (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (ell n ε) :=
  contDiffOn_univ.mp (contDiffOn_logPotential
    (coordinate n).contDiff.contDiffOn contDiffOn_const hε)

/-- The regularized negative logarithm has nonpositive trace against a positive weight. -/
theorem weightedTrace_ell_nonpos {n : ℕ} {T : RealForm (n + 2) (2 * (n + 1))}
    (hT : PositiveWeight T) {ε : ℝ} (hε : 0 < ε) (x : Model (n + 2)) :
    weightedTrace T (ddC (ell n ε) x) ≤ 0 := by
  have he : ell n ε = (-1 : ℝ) •
      (fun x => Real.log (weightedNorm (coordinate n) (fun _ => 0) x + ε)) := by
    ext y
    simp [ell, logPotential]
  have hz : regularizedCurvature (coordinate n) (fun _ => 0) ε x =
      ddC (fun x => Real.log (weightedNorm (coordinate n) (fun _ => 0) x + ε)) x := by
    simp [regularizedCurvature]
  rw [he, ddC_smul, weightedTrace_smul, ← hz]
  have hn := weightedTrace_regularizedCurvature_nonneg (ψ := fun _ => (0 : ℝ))
    isOpen_univ hT
    (coordinate n).contDiff.contDiffOn contDiffOn_const hε (mem_univ x)
  linarith

/-- The true compact signed comparison; both integrabilities are produced by native transfer. -/
theorem compact_comparison : CompactComparisonContract := by
  intro n T hT hdT hJ hpT φ hφ hc hφpos ε hε
  have h := local_ddC_transfer isOpen_univ hT.contDiffOn (fun x _ => hdT x)
    (fun x _ => hJ x) (contDiff_ell n hε).contDiffOn hφ hc (subset_univ _)
  refine ⟨h.2.2.1, h.1, h.2.2.2.2.2.symm, ?_⟩
  rw [← h.2.2.2.2.2]
  apply integral_nonpos
  intro x
  exact mul_nonpos_of_nonneg_of_nonpos (hφpos x) (weightedTrace_ell_nonpos (hpT x) hε x)

private theorem trace_sub {n : ℕ} (T : RealForm (n + 1) (2 * n))
    (a b : RealForm (n + 1) 2) : weightedTrace T (a-b) = weightedTrace T a - weightedTrace T b := by
  have he : a-b = a + (-1 : ℝ) • b := by simp [sub_eq_add_neg]
  rw [he, weightedTrace_add, weightedTrace_smul]
  ring

private theorem stage_smooth {n : ℕ} {u : Fin (n + 1) → Model (n + 1) → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (j : ℕ) (i : Fin (n + 1)) :
    ContDiff ℝ ∞ (stageForm u j i) := by
  change ContDiff ℝ ∞ (fun x => if i.val < j then omega (n + 1) else ddC (u i) x)
  split_ifs
  · exact contDiff_const
  · exact contDiffOn_univ.mp (contDiffOn_ddC isOpen_univ (hu i).contDiffOn)

private theorem stage_closed {n : ℕ} {u : Fin (n + 1) → Model (n + 1) → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (j : ℕ) (i : Fin (n + 1)) (x : Model (n + 1)) :
    _root_.extDeriv (stageForm u j i) x = 0 := by
  change _root_.extDeriv (fun y => if i.val < j then omega (n + 1) else ddC (u i) y) x = 0
  split_ifs
  · simpa [extDeriv] using
      (alternatizeUncurryFinCLM (n := 2) ℝ (Model (n + 1)) ℝ).map_zero
  · exact extDeriv_ddC isOpen_univ (hu i).contDiffOn (mem_univ x)

private theorem stage_semipositive {n : ℕ} {u : Fin (n + 1) → Model (n + 1) → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hp : ∀ i, IsPSHOn (u i) univ)
    (j : ℕ) (i : Fin (n + 1)) (x : Model (n + 1)) : SemipositiveForm (stageForm u j i x) := by
  dsimp only [stageForm]
  split_ifs
  · exact (mixed_cone_contract n).1
  · exact ⟨ddC_comp_complexJ (hu i).contDiffAt, hp i x (mem_univ x)⟩

private theorem weight_smooth {n : ℕ} {u : Fin (n + 1) → Model (n + 1) → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (i : Fin (n + 1)) : ContDiff ℝ ∞ (stageWeight u i) :=
  contDiffOn_univ.mp (contDiffOn_mixedField
    (fun k => (stage_smooth hu i.val (i.succAbove k)).contDiffOn))

private theorem weight_closed {n : ℕ} {u : Fin (n + 1) → Model (n + 1) → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (i : Fin (n + 1)) (x : Model (n + 1)) :
    _root_.extDeriv (stageWeight u i) x = 0 :=
  extDeriv_mixedField_eq_zero isOpen_univ
    (fun k => (stage_smooth hu i.val (i.succAbove k)).contDiffOn)
    (fun k y _ => stage_closed hu i.val (i.succAbove k) y) (mem_univ x)

private theorem weight_positive {n : ℕ} {u : Fin (n + 1) → Model (n + 1) → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hp : ∀ i, IsPSHOn (u i) univ)
    (i : Fin (n + 1)) (x : Model (n + 1)) : PositiveWeight (stageWeight u i x) :=
  positiveWeight_mixed _ (fun k => stage_semipositive hu hp i.val (i.succAbove k) x)

private theorem stage_continuous {n : ℕ} {u : Fin (n + 1) → Model (n + 1) → ℝ}
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (j : ℕ) : Continuous (stageDensity u j) := by
  have hc := (contDiffOn_univ.mp (contDiffOn_mixedField
    (fun i => (stage_smooth hu j i).contDiffOn))).continuous
  exact (ContinuousAlternatingMap.apply ℝ (Model (n + 1)) ℝ (realFrame n _ rfl)).continuous.comp hc

private theorem compact_weight_integrable {χ f : Model d → ℝ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hf : Continuous f) :
    Integrable (fun x => χ x * f x) :=
  (hχ.mul hf).integrable_of_hasCompactSupport hc.mul_right

private theorem cutoff_ddC {n : ℕ} {φ : Model (n + 1) → ℝ}
    {χ : Model (n + 1) → ℝ} (hχ : ∀ x ∈ tsupport φ, χ x = 1)
    (T : Model (n + 1) → RealForm (n + 1) (2 * n)) (x : Model (n + 1)) :
    χ x * weightedTrace (T x) (ddC φ x) = weightedTrace (T x) (ddC φ x) := by
  by_cases hx : x ∈ tsupport φ
  · rw [hχ x hx, one_mul]
  · have he : φ =ᶠ[𝓝 x] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hx
    rw [ddC_congr he, ddC_const]
    have hz : weightedTrace (T x) (0 : RealForm (n + 1) 2) = 0 := by
      simpa using weightedTrace_smul (T x) (0 : ℝ) (0 : RealForm (n + 1) 2)
    rw [hz, mul_zero]

/-- One genuine signed step of the logarithmically weighted mixed-factor comparison. -/
theorem weighted_stage_step {n : ℕ} {r R : ℝ} (v : Fin (n + 2) → Model (n + 2) → ℝ)
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hp : ∀ i, IsPSHOn (v i) univ)
    (hc : ∀ i, HasCompactSupport (v i - reference (n + 2) r R))
    (hn : ∀ i x, 0 ≤ v i x - reference (n + 2) r R x)
    {χ : Model (n + 2) → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχone : ∀ i x, x ∈ tsupport (v i - reference (n + 2) r R) → χ x = 1)
    {ε : ℝ} (hε : 0 < ε) (i : Fin (n + 2)) :
    (∫ x, χ x * ell n ε x * stageDensity v i.val x) ≤
      (2 * coefficient r R) * ∫ x, χ x * ell n ε x * stageDensity v (i.val + 1) x := by
  let φ := v i - reference (n + 2) r R
  have hφ : ContDiff ℝ ∞ φ := (hv i).sub (contDiff_reference r R)
  have hT := weight_positive hv hp i
  have hcomp := compact_comparison n (stageWeight v i) (weight_smooth hv i)
    (weight_closed hv i) (fun x => (hT x).1) hT φ hφ (hc i) (hn i) ε hε
  have hi (j : ℕ) : Integrable (fun x => χ x * ell n ε x * stageDensity v j x) := by
    simpa only [Pi.mul_apply, mul_assoc] using compact_weight_integrable hχ hχc
      ((contDiff_ell n hε).continuous.mul (stage_continuous hv j))
  have he (x) : χ x * ell n ε x * stageDensity v i.val x -
      (2 * coefficient r R) * (χ x * ell n ε x * stageDensity v (i.val + 1) x) =
      ell n ε x * weightedTrace (stageWeight v i x) (ddC φ x) := by
    have hd : ddC φ x = ddC (v i) x - (2 * coefficient r R) • omega (n + 2) := by
      rw [show φ = v i - reference (n + 2) r R from rfl,
        ddC_sub isOpen_univ (hv i).contDiffOn (contDiff_reference r R).contDiffOn
          (mem_univ x),
        ddC_reference]
    have hcut := cutoff_ddC (hχone i) (stageWeight v i) x
    change χ x * weightedTrace (stageWeight v i x) (ddC φ x) = _ at hcut
    rw [← hcut, hd, trace_sub, weightedTrace_smul,
      ← stageDensity_eq_trace, ← stageDensity_succ_eq_trace]
    ring
  have hh : (∫ x, χ x * ell n ε x * stageDensity v i.val x) -
      (2 * coefficient r R) * (∫ x, χ x * ell n ε x * stageDensity v (i.val + 1) x) ≤ 0 := by
    rw [← integral_const_mul, ← integral_sub (hi i.val) ((hi (i.val + 1)).const_mul _)]
    simpa only [he] using hcomp.2.2.2
  linarith

/-- Finite distinct-factor comparison with the literal reference coefficient. -/
theorem weighted_stage_bound {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (v : Fin (n + 2) → Model (n + 2) → ℝ)
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hp : ∀ i, IsPSHOn (v i) univ)
    (hc : ∀ i, HasCompactSupport (v i - reference (n + 2) r R))
    (hn : ∀ i x, 0 ≤ v i x - reference (n + 2) r R x)
    {χ : Model (n + 2) → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχone : ∀ i x, x ∈ tsupport (v i - reference (n + 2) r R) → χ x = 1)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ x, χ x * ell n ε x * stageDensity v 0 x) ≤
      ((n + 2).factorial : ℝ) * (2 * coefficient r R) ^ (n + 2) *
        ∫ x, χ x * ell n ε x := by
  let I (j : ℕ) := ∫ x, χ x * ell n ε x * stageDensity v j x
  let k := 2 * coefficient r R
  have hk : 0 ≤ k := le_of_lt (mul_pos (by norm_num) (coefficient_pos hr hR))
  have hstep (i : Fin (n + 2)) : I i.val ≤ k * I (i.val + 1) :=
    weighted_stage_step v hv hp hc hn hχ hχc hχone hε i
  have hind (j : ℕ) (hj : j ≤ n + 2) : I 0 ≤ k ^ j * I j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < n + 2 := by omega
      have hs := mul_le_mul_of_nonneg_left (hstep ⟨j, hj'⟩) (pow_nonneg hk j)
      calc I 0 ≤ k ^ j * I j := ih (by omega)
           _ ≤ k ^ j * (k * I (j + 1)) := hs
           _ = k ^ (j + 1) * I (j + 1) := by rw [pow_succ]; ring
  have he : I (n + 2) = ((n + 2).factorial : ℝ) * ∫ x, χ x * ell n ε x := by
    simp only [I, stageDensity_last]
    rw [← integral_const_mul]
    congr 1
    ext x
    ring
  have hh := hind (n + 2) le_rfl
  rw [he] at hh
  simpa only [I, k, mul_assoc, mul_left_comm] using hh

private theorem ell_eq (n : ℕ) (ε : ℝ) (x : Model (n + 2)) :
    ell n ε x = -Real.log (‖coordinate n x‖ ^ 2 + ε) := by
  simp [ell, logPotential, weightedNorm, Complex.normSq_eq_norm_sq]

/-- The raw coordinate logarithm is locally integrable for the original physical volume. -/
theorem locallyIntegrable_rawLog (n : ℕ) : LocallyIntegrable (CoordinateLog.rawLog n) volume :=
  locallyIntegrable_iff.mpr (fun _ hK => (CoordinateLog.regularization_on_compact hK).1)

private theorem rawLog_nonneg {n : ℕ} {x : Model (n + 2)} (hx : ‖x‖ ≤ 1) :
    0 ≤ CoordinateLog.rawLog n x := by
  have h : ‖coordinate n x‖ ≤ _ := (PiLp.norm_apply_le x 0).trans hx
  unfold CoordinateLog.rawLog
  apply neg_nonneg.mpr (Real.log_nonpos (sq_nonneg _) ?_)
  nlinarith [norm_nonneg (coordinate n x)]

private theorem ell_nonneg {n : ℕ} {x : Model (n + 2)} {ε : ℝ}
    (hx : ‖x‖ ≤ 1 / 2) (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) : 0 ≤ ell n ε x := by
  have h : ‖coordinate n x‖ ≤ _ := (PiLp.norm_apply_le x 0).trans hx
  rw [ell_eq]
  apply neg_nonneg.mpr (Real.log_nonpos (by linarith [sq_nonneg ‖coordinate n x‖, hε.1]) ?_)
  nlinarith [norm_nonneg (coordinate n x), hε.2]

private theorem ell_le_rawLog {n : ℕ} {x : Model (n + 2)} {ε : ℝ}
    (hx : coordinate n x ≠ 0) (hε : 0 ≤ ε) : ell n ε x ≤ CoordinateLog.rawLog n x := by
  rw [ell_eq, CoordinateLog.rawLog]
  exact neg_le_neg (Real.log_le_log (sq_pos_of_pos (norm_pos_iff.mpr hx)) (by linarith))

private theorem ae_coordinate_ne_zero (n : ℕ) :
    ∀ᵐ x : Model (n + 2), coordinate n x ≠ 0 := by
  apply ae_iff.mpr
  simpa only [not_not] using CoordinateLog.coordinate_zero_null n

/-- Full epsilon-filter convergence against any actual continuous local density. -/
theorem weighted_log_L1 {n : ℕ} {r : ℝ} (hr : r ≤ 1 / 2)
    {f : Model (n + 2) → ℝ} (hf : ContinuousOn f (Metric.closedBall 0 r)) :
    IntegrableOn (fun x => CoordinateLog.rawLog n x * f x) (Metric.ball 0 r) volume ∧
    Tendsto (fun ε : ℝ => ∫ x in Metric.ball 0 r,
      |(ell n ε x - CoordinateLog.rawLog n x) * f x|)
      (𝓝[Ioc (0 : ℝ) (1 / 4)] 0) (𝓝 0) := by
  have hK := isCompact_closedBall (0 : Model (n + 2)) r
  have hraw := (CoordinateLog.regularization_on_compact hK).1
  have hi := (hraw.mul_continuousOn hf hK).mono_set Metric.ball_subset_closedBall
  refine ⟨hi, ?_⟩
  have hb : IntegrableOn (fun x => CoordinateLog.rawLog n x * |f x|)
      (Metric.ball 0 r) volume :=
    (hraw.mul_continuousOn hf.abs hK).mono_set Metric.ball_subset_closedBall
  have hm : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 r)) :=
    (hf.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Metric.ball (0 : Model (n + 2)) r))
    (l := 𝓝[Ioc (0 : ℝ) (1 / 4)] 0)
    (F := fun ε x => |(ell n ε x - CoordinateLog.rawLog n x) * f x|)
    (f := fun _ => (0 : ℝ)) (fun x => CoordinateLog.rawLog n x * |f x|) ?_ ?_ hb ?_
  · simpa using hlim
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa only [Pi.mul_apply, Pi.sub_apply, Real.norm_eq_abs] using
      (((contDiff_ell n hε.1).continuous.aestronglyMeasurable.restrict.sub
      (hraw.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl))).mul hm).norm
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_coordinate_ne_zero n)] with x hx hx0
    have hx' : ‖x‖ ≤ 1 / 2 :=
      (by simpa only [Metric.mem_ball, dist_zero_right] using hx : ‖x‖ < r).le.trans hr
    have hpos := ell_nonneg hx' hε
    have hle := ell_le_rawLog hx0 hε.1.le
    rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonpos (sub_nonpos.mpr hle)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · filter_upwards [ae_restrict_of_ae (ae_coordinate_ne_zero n)] with x hx
    have ht : Tendsto (fun ε : ℝ => ‖coordinate n x‖ ^ 2 + ε)
        (𝓝[Ioc (0 : ℝ) (1 / 4)] 0) (𝓝 (‖coordinate n x‖ ^ 2)) := by
      simpa using tendsto_const_nhds.add
        (tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto (fun ε : ℝ => ε) (𝓝[Ioc (0 : ℝ) (1 / 4)] 0) (𝓝 0))
    have hh :=
      ((Real.continuousAt_log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).tendsto.comp ht).neg
    have he : Tendsto (fun ε => ell n ε x) (𝓝[Ioc (0 : ℝ) (1 / 4)] 0)
        (𝓝 (CoordinateLog.rawLog n x)) := by
      simpa only [ell_eq, CoordinateLog.rawLog, Function.comp_def] using hh
    simpa using ((he.sub_const (CoordinateLog.rawLog n x)).mul_const (f x)).abs

private theorem cutoff_norm {r R : ℝ} {hr : 0 < r} {hR : r < R}
    {x : Model d} (hx : cutoff d r R hr hR x ≠ 0) : ‖x‖ ≤ R := by
  have hmem : x ∈ tsupport (cutoff d r R hr hR) := subset_tsupport _ hx
  rw [(cutoff d r R hr hR).tsupport_eq] at hmem
  simpa only [Metric.mem_closedBall, dist_zero_right, cutoff] using hmem

private theorem cutoff_ell_nonneg {n : ℕ} {r R : ℝ} {hr : 0 < r} {hR : r < R}
    (hR1 : R ≤ 1 / 2) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) (x : Model (n + 2)) :
    0 ≤ cutoff (n + 2) r R hr hR x * ell n ε x := by
  by_cases hx : cutoff (n + 2) r R hr hR x = 0
  · simp [hx]
  · exact mul_nonneg (cutoff _ r R hr hR).nonneg
      (ell_nonneg ((cutoff_norm hx).trans hR1) hε)

private theorem cutoff_raw_nonneg {n : ℕ} {r R : ℝ} {hr : 0 < r} {hR : r < R}
    (hR1 : R ≤ 1 / 2) (x : Model (n + 2)) :
    0 ≤ cutoff (n + 2) r R hr hR x * CoordinateLog.rawLog n x := by
  by_cases hx : cutoff (n + 2) r R hr hR x = 0
  · simp [hx]
  · exact mul_nonneg (cutoff _ r R hr hR).nonneg
      (rawLog_nonneg ((cutoff_norm hx).trans (by linarith)))

/-- Integrability of the actual fixed reference logarithmic mass. -/
theorem cutoff_raw_integrable (n : ℕ) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    Integrable (fun x => cutoff (n + 2) r R hr hR x * CoordinateLog.rawLog n x) := by
  simpa only [smul_eq_mul] using
    (locallyIntegrable_rawLog n).integrable_smul_left_of_hasCompactSupport
      (cutoff _ r R hr hR).continuous (cutoff _ r R hr hR).hasCompactSupport

/-- Strict positivity of the explicit geometry-only logarithmic reference bound. -/
theorem bound_pos (n : ℕ) {r R : ℝ} (hr : 0 < r) (hR : r < R) (hR1 : R ≤ 1 / 2) :
    0 < bound n r R hr hR := by
  have hi : 0 ≤ ∫ x, cutoff (n + 2) r R hr hR x * CoordinateLog.rawLog n x :=
    integral_nonneg (fun x => cutoff_raw_nonneg hR1 x)
  have hc := coefficient_pos hr hR
  have hf : (0 : ℝ) < (n + 2).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold bound
  positivity

private theorem mixed_ddC_contDiffOn {n : ℕ} {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    {u : Fin (n + 2) → Model (n + 2) → ℝ} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω) :
    ContDiffOn ℝ ∞ (mixedField (fun i => ddC (u i))) Ω :=
  contDiffOn_mixedField (fun i => contDiffOn_ddC hΩ (hu i))

private theorem field_eval_continuousOn {d k : ℕ} {Ω : Set (Model d)}
    {F : Model d → RealForm d k} (hF : ContinuousOn F Ω) (b : Fin k → Model d) :
    ContinuousOn (fun x => F x b) Ω :=
  (ContinuousAlternatingMap.apply ℝ (Model d) ℝ b).continuous.comp_continuousOn hF

private theorem density_continuousOn {n : ℕ} {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    {u : Fin (n + 2) → Model (n + 2) → ℝ} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω) :
    ContinuousOn (density u) Ω := by
  have hc := field_eval_continuousOn (mixed_ddC_contDiffOn hΩ hu).continuousOn
    (realFrame (n + 1) (2 * (n + 2)) rfl)
  exact hc

/-- Normalized C0 potentials have the stated regularized mass bound, even at rank drops. -/
theorem normalized_regularized_mass {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    (hball : Metric.closedBall 0 R ⊆ Ω) {u : Fin (n + 2) → Model (n + 2) → ℝ}
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω) (hp : ∀ i, IsPSHOn (u i) Ω)
    (hb : ∀ i x, x ∈ Metric.closedBall 0 R → |u i x| ≤ 1)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) :
    IntegrableOn (fun x => ell n ε x * density u x) (Metric.ball 0 r) volume ∧
    0 ≤ (∫ x in Metric.ball 0 r, ell n ε x * density u x) ∧
    (∫ x in Metric.ball 0 r, ell n ε x * density u x) ≤ bound n r R hr hR := by
  let χ := cutoff (n + 2) r R hr hR
  let v := fun i => extension r R (u i)
  have hv (i) : ContDiff ℝ ∞ (v i) := contDiff_extension hr hR hΩ hball (hu i) (hb i)
  have hpv (i) : IsPSHOn (v i) univ :=
    isPSHOn_extension hr hR hΩ hball (hu i) (hp i) (hb i)
  have hs (i) := extension_support hr hR hΩ hball (hu i) (hb i)
  have hi : Integrable (fun x => χ x * ell n ε x * stageDensity v 0 x) := by
    simpa only [Pi.mul_apply, mul_assoc] using compact_weight_integrable χ.continuous
      χ.hasCompactSupport ((contDiff_ell n hε.1).continuous.mul (stage_continuous hv 0))
  have hpos (x) : 0 ≤ χ x * ell n ε x * stageDensity v 0 x :=
    mul_nonneg (cutoff_ell_nonneg hR1 hε x)
      (stageDensity_nonneg isOpen_univ (fun i => (hv i).contDiffOn) hpv 0 (mem_univ x))
  have he (x) (hx : x ∈ Metric.ball 0 r) :
      χ x * ell n ε x * stageDensity v 0 x = ell n ε x * density u x := by
    have hx' := Metric.ball_subset_closedBall hx
    have hχx : χ x = 1 := χ.one_of_mem_closedBall
      ((Metric.closedBall_subset_closedBall (middle_between hR).1.le) hx')
    have hd : stageDensity v 0 x = density u x := by
      change topCoeff (n := n + 1) rfl
        (mixedWedge (n + 2) (fun i => stageForm v 0 i x)) =
        topCoeff (n := n + 1) rfl (mixedWedge (n + 2) (fun i => ddC (u i) x))
      congr 2
      funext i
      simp only [stageForm, not_lt_zero]
      exact (extension_inner hr hR hΩ hball (hu i) (hb i) hx').2
    rw [hχx, one_mul, hd]
  have hib : IntegrableOn (fun x => ell n ε x * density u x) (Metric.ball 0 r) volume :=
    hi.restrict.congr (ae_restrict_of_forall_mem measurableSet_ball he)
  refine ⟨hib, ?_, ?_⟩
  · exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_ball
      (fun x hx => by
        change 0 ≤ ell n ε x * density u x
        rw [← he x hx]
        exact hpos x))
  · have hfirst : (∫ x in Metric.ball 0 r, ell n ε x * density u x) ≤
        ∫ x, χ x * ell n ε x * stageDensity v 0 x := by
      rw [← setIntegral_congr_fun measurableSet_ball he]
      exact setIntegral_le_integral hi (Eventually.of_forall hpos)
    have ht := weighted_stage_bound hr hR v hv hpv (fun i => (hs i).1)
      (fun i => extension_sub_reference_nonneg r R (u i)) χ.continuous χ.hasCompactSupport
      (fun i x hx => χ.one_of_mem_closedBall (Metric.ball_subset_closedBall ((hs i).2 hx))) hε.1
    have hiell : Integrable (fun x => χ x * ell n ε x) :=
      compact_weight_integrable χ.continuous χ.hasCompactSupport (contDiff_ell n hε.1).continuous
    have hle : (∫ x, χ x * ell n ε x) ≤ ∫ x, χ x * CoordinateLog.rawLog n x :=
      integral_mono_ae hiell (cutoff_raw_integrable n hr hR) (by
        filter_upwards [ae_coordinate_ne_zero n] with x hx
        exact mul_le_mul_of_nonneg_left (ell_le_rawLog hx hε.1.le) χ.nonneg)
    have hk : 0 ≤ ((n + 2).factorial : ℝ) * (2 * coefficient r R) ^ (n + 2) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [coefficient_pos hr hR]) _)
    exact (hfirst.trans ht).trans ((mul_le_mul_of_nonneg_left hle hk).trans
      (mul_le_mul_of_nonneg_left (by linarith :
        (∫ x, χ x * CoordinateLog.rawLog n x) ≤ 1 + ∫ x, χ x * CoordinateLog.rawLog n x) hk))

/-- Literal multilinearity of the actual distinct-factor scalar mass. -/
theorem density_smul {n : ℕ} (a : Fin (n + 2) → ℝ)
    (u : Fin (n + 2) → Model (n + 2) → ℝ) (x : Model (n + 2)) :
    density (fun i => a i • u i) x = (∏ i, a i) * density u x := by
  change topCoeff (n := n + 1) rfl
    (mixedWedge (n + 2) (fun i => ddC (a i • u i) x)) = _
  simp only [ddC_smul, mixedWedge_smul, topCoeff, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rfl

private theorem density_nonneg {n : ℕ} {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    {u : Fin (n + 2) → Model (n + 2) → ℝ} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω)
    (hp : ∀ i, IsPSHOn (u i) Ω) {x : Model (n + 2)} (hx : x ∈ Ω) :
    0 ≤ density u x :=
  mixed_top_nonneg (n + 1) _ (fun i =>
    ⟨ddC_comp_complexJ ((hu i).contDiffAt (hΩ.mem_nhds hx)), hp i x hx⟩)

/-- Positive rescaling gives the exact product of the caller's C0 bounds. -/
theorem positive_bound_regularized_mass {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    (hball : Metric.closedBall 0 R ⊆ Ω) {u : Fin (n + 2) → Model (n + 2) → ℝ}
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω) (hp : ∀ i, IsPSHOn (u i) Ω)
    (A : Fin (n + 2) → ℝ) (hA : ∀ i, 0 < A i)
    (hb : ∀ i x, x ∈ Metric.closedBall 0 R → |u i x| ≤ A i)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) :
    (∫ x in Metric.ball 0 r, ell n ε x * density u x) ≤ bound n r R hr hR * ∏ i, A i := by
  let w := fun i => (A i)⁻¹ • u i
  have hw (i) : ContDiffOn ℝ ∞ (w i) Ω := (hu i).const_smul ((A i)⁻¹ : ℝ)
  have hpw (i) : IsPSHOn (w i) Ω := by
    intro x hx v
    change 0 ≤ ddC ((A i)⁻¹ • u i) x ![v,complexJ (n + 2) v]
    rw [ddC_smul]
    exact mul_nonneg (inv_nonneg.mpr (hA i).le) (hp i x hx v)
  have hbw (i) (x) (hx : x ∈ Metric.closedBall 0 R) : |w i x| ≤ 1 := by
    change |(A i)⁻¹ * u i x| ≤ 1
    rw [abs_mul, abs_inv, abs_of_pos (hA i)]
    calc (A i)⁻¹ * |u i x| ≤ (A i)⁻¹ * A i :=
          mul_le_mul_of_nonneg_left (hb i x hx) (inv_nonneg.mpr (hA i).le)
         _ = 1 := inv_mul_cancel₀ (hA i).ne'
  have he : u = fun i => A i • w i := by
    funext i x
    simp [w, (hA i).ne']
  have hi : (∫ x in Metric.ball 0 r, ell n ε x * density u x) =
      (∏ i, A i) * ∫ x in Metric.ball 0 r, ell n ε x * density w x := by
    conv_lhs => rw [he]
    simp only [density_smul]
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  rw [hi]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left
    (normalized_regularized_mass hr hR hR1 hΩ hball hw hpw hbw hε).2.2
    (Finset.prod_nonneg (fun i _ => (hA i).le))

/-- Zero C0 bounds are admitted by a positive-bound limit, without division by zero. -/
theorem regularized_mass {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    (hball : Metric.closedBall 0 R ⊆ Ω) {u : Fin (n + 2) → Model (n + 2) → ℝ}
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω) (hp : ∀ i, IsPSHOn (u i) Ω)
    (A : Fin (n + 2) → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hb : ∀ i x, x ∈ Metric.closedBall 0 R → |u i x| ≤ A i)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) :
    IntegrableOn (fun x => ell n ε x * density u x) (Metric.ball 0 r) volume ∧
    0 ≤ (∫ x in Metric.ball 0 r, ell n ε x * density u x) ∧
    (∫ x in Metric.ball 0 r, ell n ε x * density u x) ≤ bound n r R hr hR * ∏ i, A i := by
  have hsub : Metric.closedBall (0 : Model (n + 2)) r ⊆ Ω :=
    (Metric.closedBall_subset_closedBall hR.le).trans hball
  have hd := (density_continuousOn hΩ hu).mono hsub
  have hi : IntegrableOn (fun x => ell n ε x * density u x)
      (Metric.closedBall 0 r) volume :=
    ((contDiff_ell n hε.1).continuous.continuousOn.mul hd).integrableOn_compact
    (isCompact_closedBall (0 : Model (n + 2)) r)
  refine ⟨hi.mono_set Metric.ball_subset_closedBall, ?_, ?_⟩
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact mul_nonneg (ell_nonneg
      ((by simpa only [Metric.mem_ball, dist_zero_right] using hx : ‖x‖ < r).le.trans
        (hR.le.trans hR1)) hε)
      (density_nonneg hΩ hu hp (hsub (Metric.ball_subset_closedBall hx)))
  · have hcont : Continuous (fun δ : ℝ => bound n r R hr hR * ∏ i, (A i + δ)) :=
      continuous_const.mul (continuous_finsetProd _ (fun i _ => continuous_const.add continuous_id))
    have ht : Tendsto (fun δ : ℝ => bound n r R hr hR * ∏ i, (A i + δ))
        (𝓝[>] 0) (𝓝 (bound n r R hr hR * ∏ i, A i)) := by
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    change 0 < δ at hδ
    exact positive_bound_regularized_mass hr hR hR1 hΩ hball hu hp (fun i => A i + δ)
      (fun i => by linarith [hA i, hδ])
      (fun i x hx => (hb i x hx).trans (by linarith [hδ])) hε

/-- All original singular-weight conclusions with the exact C0 product, including zero bounds. -/
theorem weighted_mass : WeightedMassContract := by
  intro n r R hr hR hR1
  let χ := cutoff (n + 2) r R hr hR
  refine ⟨χ.contDiff, χ.hasCompactSupport, χ.tsupport_eq,
    (fun _ => ⟨χ.nonneg, χ.le_one⟩), (fun _ hx => χ.one_of_mem_closedBall hx),
    cutoff_raw_integrable n hr hR, bound_pos n hr hR hR1,
    CoordinateLog.coordinate_zero_null n, ?_⟩
  intro Ω hΩ hball u A hu hp hA hb
  have hsub : Metric.closedBall (0 : Model (n + 2)) r ⊆ Ω :=
    (Metric.closedBall_subset_closedBall hR.le).trans hball
  have hd := (density_continuousOn hΩ hu).mono hsub
  have hL := weighted_log_L1 (hR.le.trans hR1) hd
  have hreg := fun ε hε => regularized_mass hr hR hR1 hΩ hball hu hp A hA hb (ε := ε) hε
  have hpos (x) (hx : x ∈ Metric.ball 0 r) : 0 ≤ density u x :=
    density_nonneg hΩ hu hp (hsub (Metric.ball_subset_closedBall hx))
  refine ⟨hpos, hL.1, ?_, ?_, hreg, hL.2, ?_⟩
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact mul_nonneg (rawLog_nonneg
      ((by simpa only [Metric.mem_ball, dist_zero_right] using hx : ‖x‖ < r).le.trans
        (by linarith))) (hpos x hx)
  · have hh (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) :
        (∫ x in Metric.ball 0 r, CoordinateLog.rawLog n x * density u x) ≤
          bound n r R hr hR * ∏ i, A i +
            ∫ x in Metric.ball 0 r, |(ell n ε x - CoordinateLog.rawLog n x) * density u x| := by
      have hierr : IntegrableOn
          (fun x => |(ell n ε x - CoordinateLog.rawLog n x) * density u x|)
          (Metric.ball 0 r) volume := by
        simpa only [IntegrableOn, Pi.sub_apply, ← sub_mul] using ((hreg ε hε).1.sub hL.1).abs
      calc
        _ ≤ ∫ x in Metric.ball 0 r, (ell n ε x * density u x +
            |(ell n ε x - CoordinateLog.rawLog n x) * density u x|) := by
          apply integral_mono_ae hL.1 ((hreg ε hε).1.add hierr)
          filter_upwards [] with x
          change CoordinateLog.rawLog n x * density u x ≤ ell n ε x * density u x +
            |(ell n ε x - CoordinateLog.rawLog n x) * density u x|
          nlinarith [neg_abs_le ((ell n ε x - CoordinateLog.rawLog n x) * density u x)]
        _ = (∫ x in Metric.ball 0 r, ell n ε x * density u x) +
            ∫ x in Metric.ball 0 r, |(ell n ε x - CoordinateLog.rawLog n x) * density u x| :=
          integral_add (hreg ε hε).1 hierr
        _ ≤ _ := add_le_add (hreg ε hε).2.2 le_rfl
    have : NeBot (𝓝[Ioc (0 : ℝ) (1 / 4)] 0) := left_nhdsWithin_Ioc_neBot (by norm_num)
    have ht := (tendsto_const_nhds (x := bound n r R hr hR * ∏ i, A i)).add hL.2
    have hh' := ge_of_tendsto ht (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hh ε hε)
    simpa only [add_zero] using hh'
  · intro w hw
    have he : (fun x => w x * density u x) =ᵐ[volume.restrict (Metric.ball 0 r)]
        (fun x => CoordinateLog.rawLog n x * density u x) := hw.mul (EventuallyEq.rfl)
    exact ⟨hL.1.congr he.symm, integral_congr_ae he⟩

/-- Complete native local logarithmically weighted distinct mixed-mass theorem. -/
theorem full_contract : FullContract := ⟨localization, compact_comparison, weighted_mass⟩

end DifferentialGeometry.ComplexDifferential.MixedLogMass
