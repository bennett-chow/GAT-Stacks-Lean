/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.SmoothKernelLipschitz

/-!
# Gradient bounds give Lipschitz bounds, without connectedness

A companion of `RicciFlow.Analysis.Heat.SmoothKernelLipschitz`: the `1`-Lipschitz form of
`edist_le_mul_riemannianEDistOf` for the Riemannian length distance on a possibly disconnected
manifold (distances between components are `∞`, so nothing is lost), and the symmetry of
`riemannianEDistOf`. Both are stated here, away from the tensor-bundle norm instances, so that
the Riemannian bundle structure of `g` is the only norm on the tangent spaces.
-/

open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **A gradient bound `1` is a `1`-Lipschitz bound** for the Riemannian length distance, on any
manifold (no connectedness). -/
theorem edist_le_riemannianEDistOf_of_gradientBound_one (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (hgrad : GradientBound g f ((1 : ℝ≥0) : ℝ))
    (x y : M) : edist (f x) (f y) ≤ riemannianEDistOf (I := I) g x y := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt (I := I) (x := x) (y := y)
      (a := 0) (b := 1) hr zero_lt_one
  have h := edist_le_mul_pathELength g hf hgrad hγ
  rw [hγ0, hγ1, ENNReal.coe_one, one_mul] at h
  exact h.trans hlen.le

/-- The Riemannian length distance is symmetric. -/
theorem riemannianEDistOf_comm_local (g : SmoothRiemannianMetric I M) (x y : M) :
    riemannianEDistOf (I := I) g x y = riemannianEDistOf (I := I) g y x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact riemannianEDist_comm (I := I)

end RicciFlow.Analysis.Heat.SmoothKernel
