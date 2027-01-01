/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalPullback
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Normalized
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DifferentialBracket

/-! # The physical scalar bracket across different chart models

Unlike the tensor defect, the scalar bracket contains the model dimension.
A genuine local diffeomorphism supplies equality of these dimensions. The
Laplacian trace is transported in one pulled-back orthonormal basis, without
assuming that the two model spaces were definitionally the same.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E F H K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [I.Boundaryless] [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N] [IsManifold I ∞ M] [IsManifold J ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless] [J.Boundaryless]
  [IsManifold I ∞ M] [IsManifold J ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] in
/-- A genuine local diffeomorphism equates the source and target model dimensions. -/
theorem localDiffeomorph_model_finrank_eq (Phi : M → N)
    (hPhi : IsLocalDiffeomorph I J ∞ Phi) (x : M) :
    Module.finrank ℝ E = Module.finrank ℝ F :=
  (hPhi.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.finrank_eq

/-- The physical Laplacian is invariant under a local metric pullback even
when the source and target use different model spaces. -/
theorem laplacian_localPull_cross_model (g : SmoothRiemannianMetric J N) (Phi : M → N)
    (hPhi : IsLocalDiffeomorph I J ∞ Phi) (f : N → ℝ)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (x : M) :
    laplacian (LeviCivita (localPullMetric g Phi hPhi))
      (localPullMetric g Phi hPhi) (f ∘ Phi) x =
        laplacian (LeviCivita g) g f (Phi x) := by
  classical
  let f' : C^∞⟮J, N; ℝ⟯ := ⟨f, hf⟩
  obtain ⟨B, hB⟩ := exists_orthonormal_basis (I := J) g (Phi x)
  let A := hPhi.mfderivToContinuousLinearEquiv (by simp) x
  let b := B.map A.symm.toLinearEquiv
  have hA (v : TangentSpace I x) : A v = mfderiv I J Phi x v := by
    exact congrArg
      (fun L : TangentSpace I x →L[ℝ] TangentSpace J (Phi x) => L v)
      (hPhi.mfderivToContinuousLinearEquiv_coe (x := x) (by simp))
  have hb_push j : mfderiv I J Phi x (b j) = B j := by
    rw [← hA]
    change A (A.symm (B j)) = B j
    exact A.apply_symm_apply _
  have hb : ∀ j k, (localPullMetric g Phi hPhi).inner x (b j) (b k) =
      if j = k then (1 : ℝ) else 0 := by
    intro j k
    rw [localPullMetric_inner, hb_push, hb_push]
    exact hB j k
  rw [laplacian_eq_sum_hessFun (localPullMetric g Phi hPhi) (f ∘ Phi)
      (hf.comp hPhi.contMDiff) x b hb,
    laplacian_eq_sum_hessFun g f hf (Phi x) B hB]
  apply Finset.sum_congr rfl
  intro j _hj
  change hessFun (localPullMetric g Phi hPhi) (f' ∘ Phi) x (b j) (b j) =
    hessFun g f' (Phi x) (B j) (B j)
  rw [hessFun_localPull (I := I) (J := J) g Phi hPhi f' x (b j) (b j)]
  simp only [hb_push]

/-- All terms, including the dimension normalization, are those of the
original scalar bracket. No dimension equality is added as a hypothesis. -/
theorem perelmanDifferentialBracket_localPull_cross_model
    (g : SmoothRiemannianMetric J N) (Phi : M → N)
    (hPhi : IsLocalDiffeomorph I J ∞ Phi) (τ : ℝ) (f : N → ℝ)
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (x : M) :
    perelmanDifferentialBracket (localPullMetric g Phi hPhi) τ (f ∘ Phi) x =
      perelmanDifferentialBracket g τ f (Phi x) := by
  have hdim := localDiffeomorph_model_finrank_eq Phi hPhi x
  simp only [perelmanDifferentialBracket, laplacian_localPull_cross_model g Phi hPhi f hf,
    normGradSqFun_localPull g Phi hPhi f x (hf.mdifferentiableAt (by simp)),
    metricScalarAt_localPull, Function.comp_apply, hdim]

end RicciFlow.VolumeDichotomy
