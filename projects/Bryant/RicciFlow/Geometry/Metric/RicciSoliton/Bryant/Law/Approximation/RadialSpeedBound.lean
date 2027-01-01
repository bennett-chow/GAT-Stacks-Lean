/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialDecay
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.SmoothReduction

/-! # Logarithmic derivative of the inverse squared normal speed -/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Along every normal ray, the speed coefficient and its logarithmic derivative stay bounded. -/
theorem inverse_speed_log_bound (he : IntrinsicSphericalEndEstimates C) :
    ∃ K ≥ 0, ∀ᶠ s in atTop, ∀ θ : E₄, ‖θ‖ = 1 →
      C.chartScalar (s • θ) < 1 ∧ |(1 - C.chartScalar (s • θ))⁻¹| ≤ 2 ∧ ∃ b,
        HasDerivAt (fun t : ℝ => (1 - C.chartScalar (t • θ))⁻¹) b s ∧ s * |b| ≤ K := by
  obtain ⟨A, hA, ha⟩ := he.curvature.scalar_differential_sq C
  have hR := (C.scalar_zero_of_leading he.scalar_leading).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  refine ⟨4 * √(2*A), by positivity, ?_⟩
  filter_upwards [eventually_comap.mp (ha.and hR), eventually_gt_atTop C.start,
    eventually_ge_atTop (1 : ℝ)] with s htail hstart hs₁
  intro θ hθ
  let x := s • θ
  let a := (1 - C.chartScalar x)⁻¹
  let d := fderiv ℝ C.chartScalar x θ
  have hx := C.ray_mem hstart hθ
  have hs := C.start_pos.trans hstart
  have hn : ‖x‖ = s := by simp [x, norm_smul, hθ, abs_of_pos hs]
  obtain ⟨hsq, hR'⟩ := htail x hn
  change C.chartScalar x < 1/2 at hR'
  have hsmall : C.chartScalar x < 1 := by linarith only [hR']
  have hp : 0 < 1 - C.chartScalar x := sub_pos.mpr hsmall
  have ha₀ : 0 < a := inv_pos.mpr hp
  have ha₂ : a ≤ 2 := (inv_le_iff_one_le_mul₀ hp).mpr (by linarith only [hR'])
  refine ⟨hsmall, (abs_of_pos ha₀).le.trans ha₂, ?_⟩
  have ht : HasDerivAt (fun t : ℝ => t • θ) θ s := by simpa using (hasDerivAt_id s).smul_const θ
  have hsm := C.chartScalar_smoothAt (x := x) (hn.symm ▸ hstart)
  have hder := (hsm.differentiableAt (by simp)).hasFDerivAt
  have hRder : HasDerivAt (fun t : ℝ => C.chartScalar (t • θ)) d s :=
    hder.comp_hasDerivAt_of_eq s ht rfl
  have hspd := ((hasDerivAt_const s (1 : ℝ)).sub hRder).inv hp.ne'
  have hd : HasDerivAt (fun t : ℝ => (1 - C.chartScalar (t • θ))⁻¹) (a^2*d) s := by
    apply hspd.congr_deriv
    change -(0-d)/(1-C.chartScalar x)^2 = a^2*d
    dsimp only [a]; field_simp [hp.ne']; ring
  refine ⟨_, hd, ?_⟩
  have hh := hsq (mfderiv I₄ I₄ C.chart x θ)
  have hmetric : C.gram x θ θ = a := by
    have hrad := C.radial_inner hx θ
    change C.gram x (radialDirection x) θ = a * ⟪radialDirection x, θ⟫_ℝ at hrad
    rwa [show radialDirection x = θ from radialDirection_ray hs hθ, real_inner_self_eq_norm_sq,
      hθ, one_pow, mul_one] at hrad
  rw [← C.fderiv_chartScalar_apply hx θ, hn] at hh
  change d^2 ≤ A / s^3 * C.gram x θ θ at hh
  rw [hmetric] at hh
  have h₂ : s^2*d^2 ≤ 2*A := by
    have h₀ := mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le 3)
    have h₁ : s^3 * (A / s^3 * a) = A*a := by field_simp [hs.ne']
    rw [h₁] at h₀
    have h₃ : s^2 ≤ s^3 := by linarith only [mul_le_mul_of_nonneg_left hs₁ (sq_nonneg s)]
    linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg d), h₀,
      mul_le_mul_of_nonneg_left ha₂ hA]
  have h₄ : s*|d| ≤ √(2*A) := (Real.le_sqrt (by positivity) (by positivity)).mpr
    (by simpa only [mul_pow, sq_abs] using h₂)
  have h₅ : a^2 ≤ 4 := by nlinarith only [mul_le_mul ha₂ ha₂ ha₀.le (by norm_num : 0 ≤ (2 : ℝ))]
  rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
  calc
    _ = a^2*(s*|d|) := by ring
    _ ≤ _ := mul_le_mul h₅ h₄ (mul_nonneg hs.le (abs_nonneg _)) (by norm_num)

end BryantBlueprint.NormalEndChart
