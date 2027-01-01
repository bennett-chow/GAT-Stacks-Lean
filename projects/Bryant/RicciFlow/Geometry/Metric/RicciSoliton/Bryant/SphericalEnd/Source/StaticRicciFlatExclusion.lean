/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticPositiveEnergy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticAffineAction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticPhysicalCoordinates

/-! # Positive scalar curvature on the original smooth cylindrical model

If the Ricci tensor vanished, Hamilton's identity and the steady equation
would give the potential a parallel gradient of constant norm. Its global
isometric translations convert the source presentation to the ordinary
heat presentation on exactly the same metric flow. The two-time four-point
contradiction excludes its weak cylindrical tangent.
-/
open Set Filter Bundle Manifold Bamler MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Metric
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
noncomputable section
universe u
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Ricci-flatness itself contradicts the raw smooth source, including
nonconstant affine steady potentials. -/
theorem not_ricciFlat_of_cylindrical_tangent (H : SmoothCylindricalModel g f) :
    ¬ ∀ x, metricRicciAt g x = 0 := by
  intro hR
  let _ := H.connected
  have hRic (x : M) (v w : TangentSpace I₄ x) : ricciTensor g x v w = 0 := by
    rw [← metricRicciAt_apply_eq_ricciTensor, hR]
    rfl
  have hS (x : M) : metricScalarAt g x = 0 := metricScalarAt_eq_zero_of_ricciTensor_eq_zero g x
    (hRic x)
  obtain ⟨C, hC, hE⟩ := H.exists_positive_hamiltonEnergy
  let c := Real.sqrt C
  have hcp : 0 < c := Real.sqrt_pos.mpr hC
  have hcc : c ^ 2 = C := Real.sq_sqrt hC.le
  let b : M → ℝ := c⁻¹ • (-(f : M → ℝ))
  have hb : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ b := by
    change ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ (fun x => c⁻¹ * -(f x))
    exact contMDiff_const.mul f.contMDiff.neg
  have hgb (x : M) : gradientFun g b x = c⁻¹ • -gradFun g f x := by
    have hf' : MDifferentiableAt I₄ 𝓘(ℝ, ℝ) (-(f : M → ℝ)) x :=
      f.contMDiff.neg.mdifferentiableAt (by simp)
    exact (gradientFun_const_smul g c⁻¹ hf').trans (congrArg (fun z : TangentSpace I₄ x => c⁻¹ • z)
      ((gradientFun_neg g (f.contMDiff.mdifferentiableAt (by simp))).trans
        (congrArg Neg.neg (gradient_eq_gradFun g f x))))
  have hu (x : M) : g.inner x (gradientFun g b x) (gradientFun g b x) = 1 := by
    have hh := hE x
    simp only [hamiltonEnergy, hS, zero_add, normGradSqFun] at hh
    rw [hgb]
    simp only [map_smul, smul_apply, smul_eq_mul, map_neg, neg_apply, hh]
    rw [← hcc]
    field_simp
  have hH (x : M) : hessFun g b x = 0 := by
    have hneg : hessFun g (-(f : M → ℝ)) x = 0 := by
      ext v w
      have hh := H.steady x v w
      change ricciTensor g x v w + hessFun g (-(f : M → ℝ)) x v w = _ at hh
      change hessFun g (-(f : M → ℝ)) x v w = (0 : ℝ)
      simpa only [hRic, zero_add, zero_div, zero_mul] using hh
    change hessFun g (c⁻¹ • (-(f : M → ℝ))) x = 0
    rw [hessFun_smul, Pi.smul_apply, hneg, smul_zero]
  let _ : RiemannianBundle (fun x : M => TangentSpace I₄ x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (Euc 4) (fun x : M => TangentSpace I₄ x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I₄ M
  let _ : CompleteSpace M := H.complete.complete
  have hG : IsMetricNorm (I := I₄) g := fun x v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  let _ : MetricSpace M := HopfRinow.riemMetricSpace (I := I₄) (M := M)
  obtain ⟨A, hd⟩ := exists_heatTranslation_of_unit_affine_potential g hG hb hu hH (-c)
  have hD (φ : M → ℝ) (x : M) :
      -c * g.inner x (gradientFun g b x) (gradientFun g φ x) =
        g.inner x (gradFun g f x) (gradientFun g φ x) := by
    rw [hgb]
    simp only [map_smul, smul_apply, smul_eq_mul, map_neg, neg_apply]
    field_simp
  obtain ⟨P, hB, hT, hp, e, he⟩ := H.limits
  have he' : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ, ℝ) ∞)
      (fun _ φ x => laplacian (LeviCivita g) g φ x +
        -c * g.inner x (gradientFun g b x) (gradientFun g φ x)) := by simpa only [hD] using he
  apply not_cylindricalSourceData_ordinary_of_ricciFlat H.complete hRic
  refine ⟨P, hB, hT, hp, A.counterCoordinates e, ?_⟩
  apply geometricPresentation_of_ordinary_solves g H.complete hRic
  · intro t x y
    exact (he.distance t _ _).trans (hd _ x y)
  intro s t hst hJ φ hφ hK hn
  exact A.counterCoordinates_solves e he' s t hst hJ hφ hK hn

/-- The scalar curvature of every smooth four-dimensional steady singularity model
with a weak unquotiented cylindrical tangent is strictly positive everywhere. -/
theorem scalar_pos_of_cylindrical_tangent (H : SmoothCylindricalModel g f) (x : M) :
    0 < metricScalarAt g x :=
  H.positive_scalar_or_ricci_flat.resolve_right H.not_ricciFlat_of_cylindrical_tangent x

end
end BryantBlueprint.SmoothCylindricalModel
