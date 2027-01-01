/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CanonicalHeatCoordinate
import RicciFlow.VolumeDichotomy.ShrinkerPullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.CanonicalCurvature

/-! # Actual canonical shrinker identities used in the local sign argument

Source: `VolumeDichotomy02.tex`, `lem:geometric-sign`, `eq:limits-scaled`;
Li–Wang II arXiv:2301.08430v1, equations (2.5)–(2.9).
All fields below are the actual canonical family, not a free limiting model.
-/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The original shrinker point corresponding to a canonical spacetime point. -/
def localSignCanonicalPoint {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (t : ℝ) (x : M) : M :=
  canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1 (canonicalFlowParameter 1 t) x

/-- Scalar-curvature rescaling at physical time s/Q. -/
def localSignScaledMetric {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (Q : ℝ) (hQ : 0 < Q) (s : ℝ) :=
  scaleMetric Q hQ (scalarCanonicalMetric hn (s / Q))

/-- The centered heat coordinate, written with denominator sqrt(Q f₀). -/
def localSignCenteredPotential {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (Q f₀ s : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  ((Q - s) / Real.sqrt (Q * f₀)) • canonicalPotential g f 1 hn.1 hn.2.1 (s / Q) +
    ContMDiffMap.const (((Module.finrank ℝ E : ℝ) * s / 2 - Q * f₀) / Real.sqrt (Q * f₀))

/-- Canonical-time admissibility for a scaled two-sided patch. -/
theorem localSign_time_mem {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q) :
    s / Q ∈ canonicalTimeDomain 1 := by
  rw [mem_canonicalTimeDomain_iff]
  have hh := (div_lt_one hQ).mpr hs
  simpa only [one_mul] using sub_pos.mpr hh

/-- Exact scalar transfer from a scaled canonical patch to the original shrinker. -/
theorem localSign_original_scalar
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q) (x : M) :
    metricScalarAt g (localSignCanonicalPoint hn (s / Q) x) =
      (Q - s) * metricScalarAt (localSignScaledMetric hn Q hQ s) x := by
  have ht := localSign_time_mem hQ hs
  have hθ : 0 < 1 - s / Q := sub_pos.mpr ((div_lt_one hQ).mpr hs)
  unfold localSignScaledMetric scalarCanonicalMetric
  rw [metricScalarAt_scaleMetric, canonicalMetricFamily_eq _ _ _ _ _ ht,
    canonicalMetric_scalar]
  simp only [one_mul]
  rw [← canonicalFlowDiffeomorph_apply]
  change _ = (Q - s) * (Q⁻¹ * ((1 - s / Q)⁻¹ * _))
  unfold localSignCanonicalPoint
  field_simp [hQ.ne', (sub_pos.mpr hs).ne']

/-- Exact potential transfer at the same original point. -/
theorem localSign_original_potential
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q) (x : M) :
    f (localSignCanonicalPoint hn (s / Q) x) =
      scalarCanonicalPotential hn (s / Q) x / (1 - s / Q) := by
  have hθ : 1 - s / Q ≠ 0 := (sub_pos.mpr ((div_lt_one hQ).mpr hs)).ne'
  change canonicalPotential g f 1 hn.1 hn.2.1 (s / Q) x = _
  unfold scalarCanonicalPotential
  field_simp [hQ.ne', (sub_pos.mpr hs).ne']

/-- The actual Hessian of the centered canonical heat coordinate in the scaled metric. -/
theorem localSign_centered_hessian
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q)
    (f₀ : ℝ) (x : M) (v w : TangentSpace I x) :
    hessFun (localSignScaledMetric hn Q hQ s) (localSignCenteredPotential hn Q f₀ s) x v w =
      ((localSignScaledMetric hn Q hQ s).inner x v w / 2 -
        (Q - s) * ricciTensor (localSignScaledMetric hn Q hQ s) x v w) /
          Real.sqrt (Q * f₀) := by
  let P := canonicalPotential g f 1 hn.1 hn.2.1 (s / Q)
  let c := (Q - s) / Real.sqrt (Q * f₀)
  let d := ((Module.finrank ℝ E : ℝ) * s / 2 - Q * f₀) / Real.sqrt (Q * f₀)
  change hessFun _ (fun y => (c • P) y + d) x v w = _
  rw [Operator.hessFun_add_const]
  change hessFun (localSignScaledMetric hn Q hQ s) (c • (P : M → ℝ)) x v w = _
  rw [hessFun_smul]
  change c * hessFun (localSignScaledMetric hn Q hQ s) P x v w = _
  unfold localSignScaledMetric
  rw [hessFun_scaleMetric, ricciTensor_scaleMetric, scaleMetric_inner]
  unfold scalarCanonicalMetric
  have ht := localSign_time_mem hQ hs
  rw [canonicalMetricFamily_eq _ _ _ _ _ ht]
  have hsol := canonicalMetric_gradientRicciSoliton g f 1 hn.1 hn.2.1 ht x v w
  simp only [one_mul] at hsol
  dsimp only [c, P]
  have hθ : 1 - s / Q ≠ 0 := (sub_pos.mpr ((div_lt_one hQ).mpr hs)).ne'
  rw [div_mul_eq_mul_div]
  congr 1
  have hcoef : (Q - s) * (1 / (1 - s / Q) / 2) = Q / 2 := by
    field_simp [hQ.ne', (sub_pos.mpr hs).ne']
  have hmul := congrArg (fun a : ℝ => (Q - s) * a) hsol
  rw [mul_add, ← mul_assoc, hcoef] at hmul
  nlinarith

omit [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M] in
/-- Spatial affine changes multiply the actual gradient norm squared by a². -/
theorem localSign_affine_normGradSq (G : SmoothRiemannianMetric I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (a b : ℝ) (x : M) :
    normGradSqFun G (fun y => a * u y + b) x = a ^ 2 * normGradSqFun G u x := by
  have hmul : MDifferentiableAt I 𝓘(ℝ) (fun y => a * u y) x :=
    mdifferentiableAt_const.mul (hu.mdifferentiable (by simp) x)
  have hg : gradientFun G (fun y => a * u y + b) x = a • gradientFun G u x := by
    rw [gradientFun_add G hmul mdifferentiableAt_const, gradientFun_const, add_zero]
    exact gradientFun_const_smul G a (hu.mdifferentiable (by simp) x)
  simp only [normGradSqFun_def, ← gradient_eq_gradFun]
  rw [hg]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- The centered potential is an affine change of the actual canonical caloric field. -/
theorem localSign_centered_eq_affine_heat
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {Q f₀ : ℝ} (hQ : 0 < Q) (hf₀ : 0 < f₀)
    (s : ℝ) :
    (localSignCenteredPotential hn Q f₀ s : M → ℝ) = fun x =>
      (Q / Real.sqrt (Q * f₀)) * scalarCanonicalHeat hn (s / Q) x +
        ((Module.finrank ℝ E : ℝ) * s / 2 - 2 * s - Q * f₀) / Real.sqrt (Q * f₀) := by
  funext x
  change ((Q - s) / Real.sqrt (Q * f₀)) *
    canonicalPotential g f 1 hn.1 hn.2.1 (s / Q) x +
      ((Module.finrank ℝ E : ℝ) * s / 2 - Q * f₀) / Real.sqrt (Q * f₀) = _
  unfold scalarCanonicalHeat scalarCanonicalPotential
  field_simp [hQ.ne', (Real.sqrt_pos.mpr (mul_pos hQ hf₀)).ne']
  ring

/-- The exact gradient norm identity of the centered field, in the actual scaled metric. -/
theorem localSign_centered_gradient_sq
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {Q s f₀ : ℝ} (hQ : 0 < Q)
    (hs : s < Q) (hf₀ : 0 < f₀) (x : M) :
    normGradSqFun (localSignScaledMetric hn Q hQ s) (localSignCenteredPotential hn Q f₀ s) x =
      scalarCanonicalPotential hn (s / Q) x / f₀ -
        (Q - s) ^ 2 * metricScalarAt (localSignScaledMetric hn Q hQ s) x / (Q * f₀) := by
  change normGradSqFun (scaleMetric Q hQ (scalarCanonicalMetric hn (s / Q)))
    (localSignCenteredPotential hn Q f₀ s) x = _
  rw [normGradSqFun_scaleMetric, localSign_centered_eq_affine_heat hn hQ hf₀,
    localSign_affine_normGradSq _ _ (scalarCanonicalHeat_smooth hn _) _ _ x,
    scalarCanonicalHeat_gradient_identity hn ((div_lt_one hQ).mpr hs)]
  unfold localSignScaledMetric
  rw [metricScalarAt_scaleMetric]
  change Q⁻¹ * ((Q / Real.sqrt (Q * f₀)) ^ 2 *
    (scalarCanonicalPotential hn (s / Q) x - (1 - s / Q) ^ 2 *
      scalarCanonicalScalar hn (s / Q) x)) = _
  rw [div_pow, Real.sq_sqrt (mul_pos hQ hf₀).le]
  change _ = scalarCanonicalPotential hn (s / Q) x / f₀ -
    (Q - s) ^ 2 * (Q⁻¹ * scalarCanonicalScalar hn (s / Q) x) / (Q * f₀)
  field_simp [hQ.ne', hf₀.ne']

/-- The scalar value relation that converts bounded centered coordinates into F/f₀≈1. -/
theorem localSign_centered_value
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {Q : ℝ} (hQ : 0 < Q)
    (f₀ s : ℝ) (x : M) :
    localSignCenteredPotential hn Q f₀ s x =
      (Q * scalarCanonicalPotential hn (s / Q) x +
        (Module.finrank ℝ E : ℝ) * s / 2 - Q * f₀) / Real.sqrt (Q * f₀) := by
  change ((Q - s) / Real.sqrt (Q * f₀)) *
    canonicalPotential g f 1 hn.1 hn.2.1 (s / Q) x +
      ((Module.finrank ℝ E : ℝ) * s / 2 - Q * f₀) / Real.sqrt (Q * f₀) = _
  rw [div_mul_eq_mul_div, ← add_div]
  congr 1
  unfold scalarCanonicalPotential
  field_simp [hQ.ne']
  ring

/-- Exact F/f₀ relation, with the two vanishing denominator errors visible. -/
theorem localSign_potential_ratio_centered
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) {Q f₀ : ℝ} (hQ : 0 < Q) (hf₀ : 0 < f₀)
    (s : ℝ) (x : M) :
    scalarCanonicalPotential hn (s / Q) x / f₀ =
      1 + localSignCenteredPotential hn Q f₀ s x / Real.sqrt (Q * f₀) -
        (Module.finrank ℝ E : ℝ) * s / (2 * Q * f₀) := by
  rw [localSign_centered_value hn hQ f₀ s x, div_div,
    Real.mul_self_sqrt (mul_pos hQ hf₀).le]
  field_simp [hQ.ne', hf₀.ne']
  ring

end RicciFlow.VolumeDichotomy
