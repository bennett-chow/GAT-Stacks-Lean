/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.VectorProduct
import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.PotentialCutoff

/-! # Drift Laplacian on radial cutoffs times vector fields -/

noncomputable section
open Set Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable [IsManifold I₄ ∞ M] [T2Space M] (g : SmoothRiemannianMetric I₄ M)
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯

/-- Product expansion of the drift connection Laplacian when the test vector
is multiplied by a cutoff in a smooth scalar coordinate. -/
theorem weightedVectorLaplacian_smoothProfile (p H : C^∞⟮I₄, M; ℝ⟯)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (U : Vec) (x : M) :
    let F : C^∞⟮I₄, M; ℝ⟯ := ⟨fun y => φ (H y), hφ.contMDiff.comp H.contMDiff⟩
    weightedVectorLaplacian g p (smoothSmul F F.contMDiff U) x =
      (deriv φ (H x) * weightedLaplacian g p H x +
        deriv (deriv φ) (H x) * g.inner x (gradFun g H x) (gradFun g H x)) • U x +
      (2 * deriv φ (H x)) • (LeviCivita g) U x (gradFun g H x) +
      φ (H x) • weightedVectorLaplacian g p U x := by
  let F : C^∞⟮I₄, M; ℝ⟯ := ⟨fun y => φ (H y), hφ.contMDiff.comp H.contMDiff⟩
  change weightedVectorLaplacian g p (smoothSmul F F.contMDiff U) x = _
  rw [weightedVectorLaplacian_smoothSmul g p F U x, show weightedLaplacian g p F x = _ from
    weightedLaplacian_scalar_comp g p H hφ x]
  have hg := gradFun_comp g (hφ.differentiable (by simp) (H x))
    (H.contMDiff.mdifferentiable (by simp) x)
  change _ + (2 : ℝ) • (LeviCivita g) U x (gradFun g (fun y => φ (H y)) x) + _ = _
  rw [hg, map_smul, smul_smul]
  rfl

end BryantBlueprint
