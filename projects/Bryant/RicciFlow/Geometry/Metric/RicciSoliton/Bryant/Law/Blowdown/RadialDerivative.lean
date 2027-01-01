/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.ScaledOperator

/-! # The axial derivative gained under soliton blow-down

For a stable tensor, its derivative in the direction corresponding to
`√r ∇p` is `r^{-1/2}` times a uniformly elliptic second-order expression.
The formula holds after pullback by any geometric convergence map.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantLaw
variable {E H M F K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [CompleteSpace F] [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    [J.Boundaryless] [T2Space N]
local notation "ST" => Tensor0SField (I := I) (M := M) (n := ∞)
local notation "TT" => Tensor0SField (I := J) (M := N) (n := ∞)

/-- The curvature-coupled rough Laplacian, with the two Ricci actions restored
to the Lichnerowicz Laplacian. -/
def roughCurvatureHeat (g : SmoothRiemannianMetric I M) (A : ST 2) {x : M}
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) : ℝ :=
  frameLichnerowicz g A b u v + A x (vec2 (I := I) (ricciSharp g x u) v) +
    A x (vec2 (I := I) u (ricciSharp g x v))

theorem roughCurvatureHeat_eq (g : SmoothRiemannianMetric I M) (A : ST 2) {x : M}
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    roughCurvatureHeat g A b u v = weightedRoughLaplacian0S g 0 A x (vec2 (I := I) u v) +
      2 * ∑ i, ∑ j, metricRm04StandardAt g x u (b i) (b j) v * A x (vec2 (I := I) (b i) (b j)) := by
  simp only [roughCurvatureHeat, frameLichnerowicz]
  ring

omit [CompleteSpace E] in
theorem roughCurvatureHeat_scaled (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (m : ℝ) (A : ST 2) {x : M} {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    roughCurvatureHeat (scaleMetric c hc g) (m • A) b u v =
      c⁻¹ * m * roughCurvatureHeat g A (unscaledFrame b c hc) u v := by
  rw [roughCurvatureHeat, roughCurvatureHeat, scaled_frameLichnerowicz, ricciSharp_scaleMetric]
  have h₀ := tensor02_eval_smul (A x) c⁻¹ 1 (ricciSharp g x u) v
  have h₁ := tensor02_eval_smul (A x) 1 c⁻¹ u (ricciSharp g x v)
  simp only [one_smul, mul_one, one_mul] at h₀ h₁
  change c⁻¹ * m * _ + m * A x (vec2 (I := I) (c⁻¹ • ricciSharp g x u) v) +
    m * A x (vec2 (I := I) u (c⁻¹ • ricciSharp g x v)) = _
  rw [h₀, h₁]
  ring

theorem roughCurvatureHeat_pullback (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (A : ST 2) (B : TT 2) (hAB : ∀ x v, A x v = B (Φ x) (fun i => mfderiv I J Φ x (v i)))
    {x : M} {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    roughCurvatureHeat (Diffeomorph.pullbackMetricCross g Φ) A b u v =
      roughCurvatureHeat g B (imageFrame Φ b) (mfderiv I J Φ x u) (mfderiv I J Φ x v) := by
  have he (w z : TangentSpace I x) :
      A x (vec2 (I := I) w z) =
        B (Φ x) (vec2 (I := J) (mfderiv I J Φ x w) (mfderiv I J Φ x z)) := by
    rw [hAB]
    apply congrArg (B (Φ x))
    funext i
    fin_cases i <;> rfl
  rw [roughCurvatureHeat, roughCurvatureHeat, pullback_frameLichnerowicz g Φ A B hAB,
    he, he, ricciSharp_pullbackMetricCross, ricciSharp_pullbackMetricCross]

/-- Exact radial derivative identity for a normalized, pulled-back stable tensor,
valid pointwise with any frame orthonormal in the rescaled metric. -/
theorem rescaled_radial_derivative (g : SmoothRiemannianMetric J N) (p : C^∞⟮J, N; ℝ⟯)
    (B : TT 2) (hB : BryantBlueprint.SteadyStabilityEquation g p B)
    (Φ : M ≃ₘ⟮I, J⟯ N) (A : ST 2) (hAB : ∀ x v, A x v = B (Φ x) (fun i => mfderiv I J Φ x (v i)))
    {r : ℝ} (hr : 0 < r) (m : ℝ) (x : M) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) (Z u v : TangentSpace I x)
    (hZ : mfderiv I J Φ x Z = Real.sqrt r • gradFun g p (Φ x))
    (hb : ∀ i j, (scaleMetric r⁻¹ (inv_pos.mpr hr) (Diffeomorph.pullbackMetricCross g Φ)).inner x
      (b i) (b j) = if i = j then 1 else 0) :
    let G := scaleMetric r⁻¹ (inv_pos.mpr hr) (Diffeomorph.pullbackMetricCross g Φ)
    covStep G 2 (m • A) x (Fin.cons Z (vec2 (I := I) u v)) =
      (Real.sqrt r)⁻¹ * roughCurvatureHeat G (m • A) b u v := by
  let H := Diffeomorph.pullbackMetricCross g Φ
  let d := mfderiv I J Φ x
  let c := unscaledFrame b r⁻¹ (inv_pos.mpr hr)
  let b' := imageFrame Φ c
  have hb' := orthonormal_imageFrame g Φ c (orthonormal_unscaledFrame H (inv_pos.mpr hr) b hb)
  let q := vec2 (I := J) (d u) (d v)
  let D := covStep g 2 B (Φ x)
  have h₀ : D (Fin.cons (gradFun g p (Φ x)) q) = roughCurvatureHeat g B b' (d u) (d v) := by
    rw [roughCurvatureHeat_eq]
    exact SteadyStabilityEquation.generator_derivative hB (Φ x) b' hb' (d u) (d v)
  have hd : covStep H 2 A x (Fin.cons Z (vec2 (I := I) u v)) = D (Fin.cons (d Z) q) := by
    apply (Tensor.cov_step_pullback g Φ A B hAB x _).trans
    apply congrArg D
    funext i
    fin_cases i <;> rfl
  have hdir : D (Fin.cons (d Z) q) = Real.sqrt r * roughCurvatureHeat g B b' (d u) (d v) := by
    rw [show d Z = Real.sqrt r • gradFun g p (Φ x) from hZ, ← tensor0S_curry_apply_cons,
      map_smul]
    change Real.sqrt r * (tensor0SCurry 2 (Φ x) D (gradFun g p (Φ x)) q) = _
    rw [tensor0S_curry_apply_cons, h₀]
  change iterCov (scaleMetric r⁻¹ (inv_pos.mpr hr) H) 2 (m • A) 1 x _ = _
  rw [Tensor.iterCov_scaleMetric, Tensor.iterCov_smul, roughCurvatureHeat_scaled,
    roughCurvatureHeat_pullback g Φ A B hAB, inv_inv]
  change m * covStep H 2 A x (Fin.cons Z (vec2 (I := I) u v)) =
    (Real.sqrt r)⁻¹ * (r * m * roughCurvatureHeat g B b' (d u) (d v))
  rw [hd, hdir]
  field_simp [(Real.sqrt_pos.mpr hr).ne']
  ring_nf
  rw [Real.sq_sqrt hr.le]
  ring

end BryantLaw
