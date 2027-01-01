/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CommonParallelProductFamily
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # The actual line-product vertical vector is the intrinsic coordinate gradient -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [T2Space M] in
/-- An actual product metric and the actual real-coordinate identity determine
the vertical vector as the genuine intrinsic gradient, with its orientation. -/
theorem product_vertical_eq_coordinate_gradient
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ, ℝ), I⟯ M) (c : C^∞⟮I, M; ℝ⟯)
    (hmetric : Diffeomorph.pullbackMetricCross g Φ = h.prod (euclideanMetric (E := ℝ)))
    (hcoord : ∀ n r, c (Φ (n, r)) = r) (n : N) (r : ℝ) :
    mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (n, r) (0, 1) = gradientFun g c (Φ (n, r)) := by
  symm
  apply gradientFun_eq_of_flat g
  ext w
  change (show ℝ from mfderiv I 𝓘(ℝ, ℝ) c (Φ (n, r)) w) =
    g.inner (Φ (n, r)) (mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (n, r) (0, 1)) w
  obtain ⟨v,hv⟩ :=
    (Φ.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (n, r)).surjective w
  change mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (n, r) v = w at hv
  have hf : (c : M → ℝ) ∘ Φ = Prod.snd := by
    funext p
    exact hcoord p.1 p.2
  have hd := mfderiv_comp_apply (n, r) (c.contMDiff.mdifferentiableAt (by simp))
    (Φ.contMDiff.mdifferentiableAt (by simp)) v
  rw [hf,mfderiv_snd] at hd
  change v.2 = (show ℝ from mfderiv I 𝓘(ℝ, ℝ) c (Φ (n, r))
    (mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (n, r) v)) at hd
  have he := congrArg (fun k : SmoothRiemannianMetric (J.prod 𝓘(ℝ, ℝ)) (N × ℝ) =>
    k.inner (n, r) (0, 1) v) hmetric
  have hi : g.inner (Φ (n, r)) (mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (n, r) (0, 1))
      (mfderiv (J.prod 𝓘(ℝ, ℝ)) I Φ (n, r) v) = v.2 := by
    calc
      _ = (Diffeomorph.pullbackMetricCross g Φ).inner (n, r) (0, 1) v :=
        (Diffeomorph.pullbackMetricCross_inner g Φ (n, r) (0, 1) v).symm
      _ = (h.prod (euclideanMetric (E := ℝ))).inner (n, r) (0, 1) v := he
      _ = h.inner n 0 v.1 + (euclideanMetric (E := ℝ)).inner r 1 v.2 :=
        SmoothRiemannianMetric.prod_inner h (euclideanMetric (E := ℝ)) (n, r) (0, 1) v
      _ = v.2 := by
        rw [map_zero]
        change 0 + (euclideanMetric (E := ℝ)).inner r 1 v.2 = v.2
        rw [zero_add]
        exact (euclideanMetric_inner (E := ℝ) r 1 (show ℝ from v.2)).trans (by
          change v.2*1 = v.2
          ring)
  rw [hv] at hd hi
  exact hd.symm.trans hi.symm
end RicciFlow.VolumeDichotomy
