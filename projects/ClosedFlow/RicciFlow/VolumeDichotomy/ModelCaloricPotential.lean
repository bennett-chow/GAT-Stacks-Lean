/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ModelPotentialCutoff
import DifferentialGeometry.Geometry.Operator.Scaling
import DifferentialGeometry.Geometry.Operator.NormGradSqScaling
import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling

/-! # Exact heat operator and gradient bounds for the scaled model potential -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private theorem canonicalHeat_gradient_eq_potential (hn : normalizedGradientRicciSoliton g f)
    (t : ℝ) (y : M) : normGradSqFun (scalarCanonicalMetric hn t) (scalarCanonicalHeat hn t) y =
      normGradSqFun (scalarCanonicalMetric hn t) (scalarCanonicalPotential hn t) y := by
  simp only [normGradSqFun_def, ← gradient_eq_gradFun]
  have h := (scalarCanonicalPotential_smooth hn t).mdifferentiable (by simp) y
  change (scalarCanonicalMetric hn t).inner y (gradientFun _ (fun z => _ + 2*t) y)
    (gradientFun _ (fun z => _ + 2*t) y) = _
  rw [gradientFun_add _ h mdifferentiableAt_const, gradientFun_const, add_zero]

/-- In the actual outer metric, the potential's squared gradient is nonnegative
and is bounded by F/Q on the whole model. -/
theorem scaledPotential_gradient_bounds (hn : normalizedGradientRicciSoliton g f)
    {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q) (y : M) :
    let F := scalarCanonicalPotential hn (s / Q)
    let G := localSignScaledMetric hn Q hQ s
    0 ≤ normGradSqFun G F y ∧ normGradSqFun G F y ≤ F y / Q := by
  intro F G
  refine ⟨normGradSqFun_nonneg G F y,?_⟩
  have ht := (div_lt_one hQ).mpr hs
  change normGradSqFun (scaleMetric Q hQ _) _ y ≤ _
  rw [normGradSqFun_scaleMetric, ← canonicalHeat_gradient_eq_potential,
    scalarCanonicalHeat_gradient_identity hn ht, div_eq_inv_mul (F y) Q]
  exact mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (sq_nonneg _) (scalarCanonicalScalar_nonneg hn ht y)))
    (inv_nonneg.mpr hQ.le)

/-- With scaled time s and metric G(s), the drift of F is exactly −2/Q. -/
theorem scaledPotential_forced_heat (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q) (y : M) :
    let F := fun r => scalarCanonicalPotential hn (r / Q)
    let G := localSignScaledMetric hn Q hQ s
    HasDerivAt (fun r => F r y) (laplacian (LeviCivita G) G (F s) y - 2/Q) s := by
  intro F G
  let t := s / Q
  let gₜ := scalarCanonicalMetric hn t
  have ht : t < 1 := (div_lt_one hQ).mpr hs
  have h := ((scalarCanonicalHeat_heat hn hdim ht y).comp s ((hasDerivAt_id s).div_const Q)).sub
    (((hasDerivAt_id s).div_const Q).const_mul 2)
  have hF := scalarCanonicalPotential_smooth hn t
  have hgrad := (gradientFun_contMDiffAt gₜ (hF.contMDiffAt (x := y))).mdifferentiableAt (by simp)
  have hsc : laplacian (LeviCivita G) G (F s) y =
      Q⁻¹ * laplacian (LeviCivita gₜ) gₜ (F s) y := by
    change laplacian (LeviCivita (scaleMetric Q hQ gₜ)) (scaleMetric Q hQ gₜ) _ _ = _
    rw [show LeviCivita (scaleMetric Q hQ gₜ) = LeviCivita gₜ from lcConn_scaleMetric Q hQ gₜ,
      laplacian_scaleMetric Q hQ _ gₜ hgrad]
  have he : scalarCanonicalHeat hn t = fun z => 2*t + F s z := by
    funext z
    exact add_comm _ _
  have hl : laplacian (LeviCivita gₜ) gₜ (scalarCanonicalHeat hn t) y =
      laplacian (LeviCivita gₜ) gₜ (F s) y := by
    rw [he,laplacian_add_const _ _ _ (Eventually.of_forall (hF.mdifferentiable (by simp))) hgrad]
  convert h using 1
  · funext r
    change _ = scalarCanonicalPotential hn (r/Q) y + 2*(r/Q) - 2*(r/Q)
    ring
  · rw [hsc]
    change _ = laplacian (LeviCivita gₜ) gₜ (scalarCanonicalHeat hn t) y * (1/Q) - 2*(1/Q)
    rw [hl]
    ring

end RicciFlow.VolumeDichotomy
