/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Family.WithinRegularity
import RicciFlow.Geometry.Metric.Family.ModelChange
import RicciFlow.Geometry.Manifold.IdentityModel

/-!
# Actual spatial operators through time endpoints in arbitrary normed models

A linear identity change to a Euclidean model proves the existing operator
regularity on the exact same time set. Actual metric pullback identities then
recover the original scalar curvature, Laplacian and squared gradient length.
The original model norm and all original functions remain unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold
open scoped ContDiff Manifold
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ℝ → SmoothRiemannianMetric I M) {A : Set ℝ}
  (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (A ×ˢ univ))

include hg

/-- The actual scalar curvature is jointly smooth through endpoints in any
finite-dimensional normed model, on the original arbitrary time set. -/
theorem contMDiffOn_scalar_of_joint_metric_normed :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => metricScalarAt (g p.1) p.2) (A ×ˢ univ) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F (by simp [F])).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let := boundaryless_modelChange (I := I) e
  let G := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  let Ψ := timeModelDiffeomorph Φ
  have hΨ (q : ℝ × M) : Ψ q = q := identity_diffeomorph_time_product Φ (fun _ => rfl) q
  have hG := modelChangeMetric_contMDiffOn e g A hg
  have hs := contMDiffOn_scalar_of_joint_metric G hG
  have hh := (contMDiffOn_iff_of_identity_diffeomorph Ψ hΨ le_rfl).mpr hs
  exact hh.congr (fun p _ => (modelChangeMetric_scalar e (g p.1) p.2).symm)

/-- The actual Laplacian of a smooth scalar family remains jointly smooth on
any time set in the original arbitrary normed model, including its endpoints. -/
theorem contMDiffOn_laplacian_of_joint_metric_within_normed {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (A ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => laplacian (LeviCivita (g p.1)) (g p.1) (u p.1) p.2)
      (A ×ˢ univ) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F (by simp [F])).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let := boundaryless_modelChange (I := I) e
  let G := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  let Ψ := timeModelDiffeomorph Φ
  have hΨ (q : ℝ × M) : Ψ q = q := identity_diffeomorph_time_product Φ (fun _ => rfl) q
  have hG := modelChangeMetric_contMDiffOn e g A hg
  have huG := (contMDiffOn_iff_of_identity_diffeomorph Ψ hΨ le_rfl).mp hu
  have hs := contMDiffOn_laplacian_of_joint_metric_within G hG huG
  have hh := (contMDiffOn_iff_of_identity_diffeomorph Ψ hΨ le_rfl).mpr hs
  apply hh.congr
  intro p hp
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u p.1) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨hp.1, mem_univ x⟩)
  exact (modelChangeMetric_laplacian e (g p.1) (hus.of_le (by simp)).contMDiffAt).symm

/-- The actual squared metric gradient length is jointly smooth on the same
arbitrary time set in any finite-dimensional normed model. -/
theorem contMDiffOn_gradient_energy_of_joint_metric_within_normed {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (A ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (g p.1).inner p.2 (gradientFun (g p.1) (u p.1) p.2)
        (gradientFun (g p.1) (u p.1) p.2)) (A ×ˢ univ) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F (by simp [F])).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let := boundaryless_modelChange (I := I) e
  let G := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  let Ψ := timeModelDiffeomorph Φ
  have hΨ (q : ℝ × M) : Ψ q = q := identity_diffeomorph_time_product Φ (fun _ => rfl) q
  have hG := modelChangeMetric_contMDiffOn e g A hg
  have huG := (contMDiffOn_iff_of_identity_diffeomorph Ψ hΨ le_rfl).mp hu
  have hs := contMDiffOn_gradient_energy_of_joint_metric_within G hG huG
  have hh := (contMDiffOn_iff_of_identity_diffeomorph Ψ hΨ le_rfl).mpr hs
  apply hh.congr
  intro p hp
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u p.1) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨hp.1, mem_univ x⟩)
  exact (modelChangeMetric_gradient_energy e (g p.1) (hus.mdifferentiableAt (by simp))).symm

end RicciFlow.Geometry.Operator
