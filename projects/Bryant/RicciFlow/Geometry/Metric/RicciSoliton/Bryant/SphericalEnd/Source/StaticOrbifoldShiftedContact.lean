/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeightHeatBarrier
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Endpoint

/-! # Shifted scalar curvature at a negative distance-cutoff contact

The calculation of `steady_scalar_cutoff_contact` only requires the differential
upper bound by minus one half the square of the tested function. At a negative
value of R+a with a nonnegative, the same bound follows from the scalar equation.
-/
noncomputable section
open Set Filter Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Negative cutoff contact for a scalar supersolution of the steady scalar inequality. -/
theorem cutoff_contact_of_quadratic_upper (g : SmoothRiemannianMetric I₄ M)
    (f R ρ : C^∞⟮I₄, M; ℝ⟯) (x : M) {T D : ℝ} (hT : ρ x < T)
    (hρ : normGradSqFun g ρ x = 1) (hD : weightedLaplacian g (-f) ρ x ≤ D)
    (hR : R x < 0) (hLR : weightedLaplacian g (-f) R x ≤ -(R x ^ 2) / 2)
    (hmin : IsLocalMin (fun y => (T - ρ y) ^ 2 * R y) x) :
    (T - ρ x) ^ 2 * (-R x) ≤ 4 * (T - ρ x) * D + 12 := by
  let φ := fun z : ℝ => (T-z)^2
  have hφ : ContDiff ℝ ∞ φ := (contDiff_const.sub contDiff_id).pow 2
  let χ : C^∞⟮I₄, M; ℝ⟯ := ⟨φ ∘ ρ,hφ.contMDiff.comp ρ.contMDiff⟩
  let b := T-ρ x
  have hb : 0 < b := sub_pos.mpr hT
  have hx : χ x = b^2 := rfl
  have h' : deriv φ = fun z => -2*(T-z) := by
    funext z
    have hd : HasDerivAt φ (-2*(T-z)) z := by
      convert! (((hasDerivAt_id z).const_sub T).pow 2) using 1
      dsimp [φ]
      ring
    exact hd.deriv
  have h'' : deriv (deriv φ) (ρ x) = 2 := by
    rw [h']
    convert (((hasDerivAt_id (ρ x)).const_sub T).const_mul (-2)).deriv using 1 <;> norm_num
  have hLχ : weightedLaplacian g (-f) χ x =
      -2*b * weightedLaplacian g (-f) ρ x + 2 := by
    rw [weightedLaplacian_scalar_comp g (-f) ρ hφ, h'',h',hρ]
    ring
  have hgχ : gradFun g χ x = (-2*b) • gradFun g ρ x := by
    have h := gradientFun_comp g (hφ.differentiable (by simp) (ρ x))
      (ρ.contMDiff.mdifferentiable (by simp) x)
    change gradFun g χ x = deriv φ (ρ x) • gradFun g ρ x at h
    rwa [h'] at h
  have hm : IsLocalMin (⇑(χ*R) : M → ℝ) x := hmin
  have hz := gradientFun_eq_zero_at_spatial_min g hm
    ((χ*R).contMDiff.mdifferentiable (by simp) x)
  have hmul := gradientFun_mul g (χ.contMDiff.mdifferentiable (by simp) x)
    (R.contMDiff.mdifferentiable (by simp) x)
  change gradFun g (⇑(χ*R)) x = χ x • gradFun g R x + R x • gradFun g χ x at hmul
  change gradFun g (⇑(χ*R)) x = 0 at hz
  rw [hmul,hgχ,hx] at hz
  have hpair := congrArg (g.inner x (gradFun g ρ x)) hz
  change g.inner x (gradFun g ρ x) (gradFun g ρ x) = 1 at hρ
  simp only [map_add,map_smul,smul_eq_mul,hρ,map_zero,mul_one] at hpair
  have hpair' : b * g.inner x (gradFun g ρ x) (gradFun g R x) = 2 * R x := by
    apply (mul_left_cancel₀ hb.ne' (b := _) (c := _))
    nlinarith only [hpair]
  have hcross : 2*g.inner x (gradFun g χ x) (gradFun g R x) = -8*R x := by
    rw [hgχ]
    rw [map_smul]
    simp only [smul_apply,smul_eq_mul]
    linarith only [show 2 * (-2*b*g.inner x (gradFun g ρ x) (gradFun g R x)) =
      -4 * (b*g.inner x (gradFun g ρ x) (gradFun g R x)) by ring,hpair']
  have hL := weightedLaplacian_nonneg_of_localMin g (-f) (χ*R) hm
  rw [weightedLaplacian_mul,hx,hcross,hLχ] at hL
  have hLD := mul_le_mul_of_nonneg_left hD (mul_nonneg (neg_nonneg.mpr hR.le) hb.le)
  change b^2 * (-R x) ≤ 4*b*D+12
  apply (mul_le_mul_iff_left₀ (neg_pos.mpr hR)).mp
  nlinarith only [hL,hLD,mul_le_mul_of_nonneg_left hLR (sq_nonneg b)]

/-- The same contact estimate holds after any nonnegative constant shift of scalar curvature. -/
theorem shifted_steady_scalar_cutoff_contact (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯) (hs : gradientRicciSoliton g (-f) 0)
    (a : ℝ) (ha : 0 ≤ a) (ρ : C^∞⟮I₄, M; ℝ⟯) (x : M) {T D : ℝ} (hT : ρ x < T)
    (hρ : normGradSqFun g ρ x = 1) (hD : weightedLaplacian g (-f) ρ x ≤ D)
    (hR : metricScalarAt g x + a < 0)
    (hmin : IsLocalMin (fun y => (T - ρ y) ^ 2 * (metricScalarAt g y + a)) x) :
    (T - ρ x)^2 * (-(metricScalarAt g x + a)) ≤ 4 * (T - ρ x) * D + 12 := by
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  let S := R + ContMDiffMap.const a
  apply cutoff_contact_of_quadratic_upper g f S ρ x hT hρ hD hR _ hmin
  have hRs := gradientRicciSoliton_weightedLaplacian_scalar hs x
  have hn := BryantComparison.trace_sq_div_four_le_ricci_norm g x
  change weightedLaplacian g (-f) R x = _ at hRs
  have hsq : (R x + a)^2 ≤ (R x)^2 := by
    change R x + a < 0 at hR
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos ha hR.le, sq_nonneg a]
  change weightedLaplacian g (-f) (R + ContMDiffMap.const a) x ≤ -((R x+a)^2)/2
  rw [weightedLaplacian_add, weightedLaplacian_const, add_zero, hRs]
  change (R x)^2 / 4 ≤ _ at hn
  linarith

end BryantBlueprint.SphericalEnd
