/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.BracketDerivativeBound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialDecay
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.SmoothReduction

/-! # Decay of the first derivative of the drift bracket on the normal end -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.DivergenceTheorem
open BryantLaw

namespace BryantBlueprint.NormalEndChart

local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M]
  [IsManifold I₄ ∞ M] [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; E₄, (TangentSpace I₄ : M → Type _)⟯

private theorem sqrt_rate {r K v : ℝ} (k : ℕ) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hv : v ≤ K / r ^ k) : √v ≤ √K / (√r) ^ k := by
  apply (Real.sqrt_le_sqrt hv).trans_eq
  rw [Real.sqrt_div hK, show r ^ k = ((√r) ^ k) ^ 2 by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hr], Real.sqrt_sq (by positivity)]

private theorem bracket_rate {s a b c d e : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) :
    8 * (2 * (a / s^3)^2 * (b*s) + (c / s^4 * (b*s) + d * (a / s^3)) +
      a / s^3 * (b*s) * (e / s^2)) ≤
    8 * (2*a^2*b + (c*b + d*a) + a*b*e) / s^3 := by
  have hp : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have h₁ := div_le_self (show 0 ≤ 2*a^2*b by positivity) (one_le_pow₀ hs (n := 2))
  have h₂ := div_le_self (show 0 ≤ a*b*e by positivity) hs
  calc
    _ = 8 * ((2*a^2*b)/s^2 + (c*b + d*a) + (a*b*e)/s) / s^3 := by
      field_simp [hp.ne']
    _ ≤ _ := by gcongr

/-- A bounded first covariant derivative of a rotation and the original scaled
curvature estimates imply inverse three-halves decay for its differentiated
bracket. The zeroth order bracket identity holds on a full neighborhood of
each sufficiently high point, allowing differentiation in all four directions. -/
theorem rotation_bracket_gradient_decay [SigmaCompactSpace M] (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (A : E₄ →L[ℝ] E₄) (U : Vec)
    (hU : ∀ x : E₄, C.start + 2 ≤ ‖x‖ → C.chartField U x = A x)
    (ha : ∀ x : E₄, ⟪x, A x⟫_ℝ = 0)
    (hDU : ∃ D ≥ 0, ∀ᶠ x in L∞, √(normSq0S g (C.chart x) 2
      (metricNabla0S g (metricDualOneForm g U) (C.chart x))) ≤ D) :
    ∃ L ≥ 0, ∀ᶠ x in L∞, √(normSq0S g (C.chart x) 2 (metricNabla0S g
      (metricDualOneForm g (lieBracketSection U (gradG g (-f)))) (C.chart x))) ≤
        L / (‖x‖ * √‖x‖) := by
  let B := lieBracketSection U (gradG g (-f))
  let P := fun y : M => (1 - metricScalarAt g y) • B y =
    g.inner y (gradFun g (metricScalarAt g) y) (U y) • gradFun g f y
  have hr : Tendsto (norm : E₄ → ℝ) L∞ atTop := tendsto_comap
  have hhalf : ∀ᶠ x in L∞, C.chartScalar x ≤ 1/2 := by
    filter_upwards [he.scalar_leading.eventually (gt_mem_nhds (by norm_num : (3/2 : ℝ) < 2)),
      hr.eventually_gt_atTop 4] with x h hx
    change ‖x‖ * C.chartScalar x < 2 at h
    by_contra! hc
    nlinarith only [h, hx, mul_pos (by linarith : 0 < ‖x‖) (sub_pos.mpr hc)]
  obtain ⟨t, ht⟩ := C.high_potential_of_eventually_chart (P := P) (by
    filter_upwards [hhalf, hr.eventually_gt_atTop (C.start+2)] with x h hx
    exact C.rotation_bracket_factor A U hU ha hx (by linarith))
  obtain ⟨K, hK, hk⟩ := he.curvature.scalar_covariant_decay C 1
  obtain ⟨H, hH, hh⟩ := he.curvature.scalar_covariant_decay C 2
  obtain ⟨J, hJ, hj⟩ := he.curvature.ricci_decay C
  obtain ⟨D, hD, hd⟩ := hDU
  let a := √K
  let b := √(8*‖A‖^2)
  let c := √H
  let e := √J
  let L := 8 * (2*a^2*b + (c*b + D*a) + a*b*e)
  refine ⟨L, by dsimp [L, a, b, c, e]; positivity, ?_⟩
  filter_upwards [hk, hh, hj, hd, he.uniform_round.rotation_length_sq A ha, hhalf,
    hr.eventually_gt_atTop (C.start+2), hr.eventually_gt_atTop t, hr.eventually_ge_atTop 1] with
      x hk hh hj hd hu hsc hstart ht' hx
  let y := C.chart x
  let s := √‖x‖
  have hs' : 1 ≤ s := (Real.one_le_sqrt).mpr hx
  have hsrc := (C.source_iff x).mpr (show C.start < ‖x‖ by linarith)
  have hsuper : t < f y := (C.potential_eq x hsrc).symm ▸ ht'
  have hgerm : ∀ᶠ z in 𝓝 y, P z :=
    (f.contMDiff.continuous.continuousAt.eventually (lt_mem_nhds hsuper)).mono fun z hz =>
      ht z (le_of_lt hz)
  let T := gradFun g (metricScalarAt g) y
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  have hkt : g.inner y T T = normSq0S g y 1 (iterCov g 0 (scalarCurvatureTensor g) 1 y) := by
    change _ = normSq0S g y 1 (metricNabla0S g (scalarCurvatureTensor g) y)
    rw [metricNabla_scalarCurvatureTensor]
    exact (tensorSquare_metricDual (g := g) (gradG g R) y).symm
  have hκ : √(g.inner y T T) ≤ a / s ^ 3 := by
    rw [hkt]
    exact sqrt_rate 3 (norm_nonneg x) hK hk
  have hV := sqrt_rate 4 (norm_nonneg x) hH hh
  have hRic := sqrt_rate 2 (norm_nonneg x) hJ hj
  have hpush := C.chartField_push U hsrc
  rw [hU x hstart.le] at hpush
  have hu' : √(g.inner y (U y) (U y)) ≤ b*s := by
    rw [← hpush]
    exact (Real.sqrt_le_sqrt hu).trans_eq (Real.sqrt_mul (by positivity) _)
  have hb := rotation_bracket_derivative_bound hs U B hgerm hsc
  apply hb.trans
  calc
    _ ≤ 8 * (2*(a/s^3)^2*(b*s) + (c/s^4*(b*s) + D*(a/s^3)) + a/s^3*(b*s)*(e/s^2)) := by
      dsimp only
      gcongr
    _ ≤ L / s^3 := bracket_rate hs' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [pow_succ, show s^2 = ‖x‖ from Real.sq_sqrt (norm_nonneg _)]

end BryantBlueprint.NormalEndChart
