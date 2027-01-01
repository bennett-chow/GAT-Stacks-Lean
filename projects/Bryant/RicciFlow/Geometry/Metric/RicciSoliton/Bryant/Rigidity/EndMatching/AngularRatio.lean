/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.TraceCoefficient
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.AngularBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ScalarFields

/-! # Transport equation for the angular metric divided by the model squared radius -/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Difference of the logarithmic trace coefficients at the actual and model level. -/
def traceError (B : ℝ → ℝ) (c : ℝ) (x : Euc 4) :=
  angularTraceCoefficient (metricScalarAt g (C.chart x))
    (-2 * ricciTensor g (C.chart x) (C.normalVector x) (C.normalVector x)) -
  angularTraceCoefficient (B (‖x‖ + c)) (deriv B (‖x‖ + c))

/-- The scalar and radial Ricci tracking estimates control the trace part of the
transport equation. -/
theorem traceError_value {B : ℝ → ℝ} (hB : ReferenceScalar B) {c : ℝ}
    (hsc : TailExp norm (fun x => metricScalarAt g (C.chart x) - B (‖x‖ + c)))
    (hp : TailExp norm (fun x => -2 * ricciTensor g (C.chart x)
      (C.normalVector x) (C.normalVector x) - deriv B (‖x‖ + c))) :
    TailExp norm (C.traceError B c) := by
  have hArg : Tendsto (fun x : Euc 4 => ‖x‖ + c) ∞₄ atTop :=
    tendsto_atTop_add_const_right _ c tendsto_comap
  have hB₀ := (tendsto_zero_of_mul_argument hB.leading).comp hArg
  have hR₀ := C.chartScalar_zero hB hsc
  have hP := ((hB₀.const_mul (2 : ℝ)).add (hB.slope_zero.comp hArg)).abs
  simp only [mul_zero, add_zero, abs_zero] at hP
  apply tailExp_angularTraceCoefficient hsc hp
  filter_upwards [hR₀.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hB₀.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hP.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3))] with x hR hB hp
  exact ⟨hR.le, hB.le, hp.le⟩

/-- Actual derivative of the dimensionless angular ratio, expressed by the trace
coefficient difference and the intrinsic trace-free tangential Ricci. -/
def angularRatioDerivative (B a : ℝ → ℝ) (c : ℝ) (x v w : Euc 4) : ℝ :=
  let V := C.tangentVector x v
  let W := C.tangentVector x w
  let p := C.chart x
  ‖x‖ ^ 2 / shiftedRadiusSq a c ‖x‖ *
    (C.traceError B c x * g.inner p V W +
      2 * (1 - metricScalarAt g p)⁻¹ * C.tangentialShear x V W)

private theorem angular_derivative_algebra {s R N G A B P β : ℝ}
    (hR : R < 1) (hβ : β ≠ 0) :
    (2 * (1 - R)⁻¹ * (s ^ 2 * A) * β -
      s ^ 2 * G * (angularTraceCoefficient B P * β)) / β ^ 2 =
    s ^ 2 / β * ((angularTraceCoefficient R (-2 * N) - angularTraceCoefficient B P) * G +
      2 * (1 - R)⁻¹ * (A - (R - N) / 3 * G)) := by
  unfold angularTraceCoefficient
  field_simp [hβ, (sub_pos.mpr hR).ne']
  ring

/-- Exact ODE in a fixed transported angular direction. -/
theorem hasDerivAt_angular_ratio {a B : ℝ → ℝ} {c s : ℝ} (hsol : PositiveSolitonChart g f)
    (hs : C.start < s) {θ : Euc 4} (hθ : ‖θ‖ = 1) (v w : Euc 4)
    (hR : metricScalarAt g (C.chart (s • θ)) < 1)
    (hβ : shiftedRadiusSq a c s ≠ 0)
    (hβ' : HasDerivAt (shiftedRadiusSq a c)
      (angularTraceCoefficient (B (s + c)) (deriv B (s + c)) * shiftedRadiusSq a c s) s) :
    HasDerivAt (fun t => C.angularForm t θ v w / shiftedRadiusSq a c t)
      (C.angularRatioDerivative B a c (s • θ) v w) s := by
  have hsp := C.start_pos.trans hs
  have hnorm : ‖s • θ‖ = s := by simp [norm_smul, hθ, abs_of_pos hsp]
  have hangle := radialDirection_ray hsp hθ
  have hh := (C.hasDerivAt_angularForm hsol hs hθ v w hR).div hβ' hβ
  apply hh.congr_deriv
  unfold angularRatioDerivative traceError tangentVector angularRicciForm angularForm
    tangentialShear
  dsimp only
  rw [hnorm, hangle]
  exact angular_derivative_algebra hR hβ

private theorem bound_ratio_derivative {t J β G D S a k : ℝ}
    (hJ : 1 ≤ J) (hβ : 1 ≤ β) (hG : |G| ≤ J * k) (hk : 0 ≤ k) (ha : |a| ≤ 2) :
    |t ^ 2 / β * (D * G + 2 * a * S)| ≤ (k + 4) * (t ^ 2 * J * (|D| + |S|)) := by
  have hJ₀ : 0 ≤ J := by linarith
  have hβp : 0 < β := by linarith
  have hL : 0 ≤ k + 4 := by linarith
  have hJk : 4 ≤ J * (k + 4) := (by linarith : 4 ≤ k + 4) |>.trans (le_mul_of_one_le_left hL hJ)
  have hA : |D * G + 2 * a * S| ≤ J * (k + 4) * (|D| + |S|) := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [mul_add]
    apply add_le_add
    · rw [mul_comm |D|]
      gcongr
      exact hG.trans (by gcongr; linarith)
    · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      linarith only [ha, hJk]
  rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg t) hβp.le)]
  apply (mul_le_mul (div_le_self (sq_nonneg t) hβ) hA (abs_nonneg _) (sq_nonneg t)).trans_eq
  ring

/-- The derivative of the normalized angular ratio is exponentially small uniformly
in the direction, for each fixed pair of Cartesian test vectors. -/
theorem angularRatioDerivative_value {a B : ℝ → ℝ} {c : ℝ}
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) ∞₄ (𝓝 0))
    (htrace : TailExp norm (C.traceError B c)) (hg : PolynomialJetGrowth C.gram)
    (hS : C.TangentialRicciSmall) (hβ : ∀ᶠ t in atTop, 1 ≤ shiftedRadiusSq a c t)
    (v w : Euc 4) : TailExp norm (fun x => C.angularRatioDerivative B a c x v w) := by
  have herr := htrace.abs.add (C.tangentShear_value hg hS v w).abs
  obtain ⟨m, hm⟩ := C.gramNorm_bounds hg
  let k := 2 * ‖v‖ * (2 * ‖w‖)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  apply (herr.pow_mul (2 + m)).of_norm_le_mul (K := k + 4) (by positivity)
  filter_upwards [hm, tendsto_comap.eventually hβ, tendsto_comap.eventually
    (eventually_ge_atTop (1 : ℝ)), hR.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with x hmx hb hx₁ hRx
  have hp : 0 < ‖x‖ := by linarith
  have hden : 0 < 1 - metricScalarAt g (C.chart x) := by linarith
  have hinv : |(1 - metricScalarAt g (C.chart x))⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hden), inv_le_comm₀ hden (by norm_num)]
    linarith
  have hG := C.tangent_paired_bound hp hmx.1 v w
  rw [mul_assoc] at hG
  have he := bound_ratio_derivative (t := ‖x‖) (one_le_pow₀ hx₁) hb hG hk hinv
    (D := C.traceError B c x) (S := C.tangentialShear x (C.tangentVector x v) (C.tangentVector x w))
  change |C.angularRatioDerivative B a c x v w| ≤ (k + 4) *
    abs (‖x‖ ^ (2 + m) * (|C.traceError B c x| +
      |C.tangentialShear x (C.tangentVector x v) (C.tangentVector x w)|))
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hp.le _) (add_nonneg (abs_nonneg _) (abs_nonneg _))),
    pow_add]
  exact he

end BryantBlueprint.NormalEndChart
