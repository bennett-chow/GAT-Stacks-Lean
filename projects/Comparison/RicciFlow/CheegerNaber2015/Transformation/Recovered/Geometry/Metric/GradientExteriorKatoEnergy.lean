/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Connection.NormGradient
import DifferentialGeometry.Geometry.Connection.ChartFrame.OrthonormalBasis
import DifferentialGeometry.Geometry.Metric.ExteriorEndomorphismBundle
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.GradientExteriorEnergy
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExteriorNorm
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.ExteriorPower
import DifferentialGeometry.Geometry.Metric.ExteriorPowerRiemannian

/-! Actual Kato bound for a differential wedge from finite gradient and Hessian data. -/
noncomputable section
open Bundle Manifold CovariantDerivative
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry
open Geometry.Connection Geometry.Operator Geometry.Curvature Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual squared differential-wedge norm satisfies a pointwise Kato bound
in terms of the original Hessian energies. No harmonicity or Hessian smallness
is assumed, and every rank, including rank loss and degree zero, is allowed. -/
theorem normGradSqFun_exterior_norm_sq_le_hessian_energy
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {k : ℕ} (u : Fin k → M → ℝ) (hu : ∀ a, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u a))
    (x : M) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun y =>
      letI : NormedSpace ℝ (TangentSpace I y) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I y →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I y →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) y)‖;
    normGradSqFun g (fun y => q y ^ 2) x ≤
      4 * (L ^ (2 * (k - 1)) * (k : ℝ) *
        ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)) * q x ^ 2 := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
    instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) := fun y =>
    (targetNorm y).toSeminormedAddCommGroup
  let targetInner : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := fun y =>
      Bundle.instInnerProductSpaceReal y
  let : ∀ y : M, FiniteDimensional ℝ (TangentSpace I y) := fun _ => inferInstance
  let := Bundle.ExteriorPower.totalSpaceTopology E (TangentSpace I : M → Type _) k
  let := Bundle.ExteriorPower.fiberBundle E (TangentSpace I : M → Type _) k
  let := Bundle.ExteriorPower.vector_bundle E (TangentSpace I : M → Type _) k
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞)
    E (TangentSpace I : M → Type _) k
  let := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞)
    E (TangentSpace I : M → Type _) k
  let cov := @CovariantDerivative.exteriorPower E _ _ _ H _ I M _ _ _ _ E _ _ _
    (TangentSpace I : M → Type _) _ targetNorm targetInner
    TangentSpace.fiberBundle _ _ (LeviCivita g) k
  have hc : @CovariantDerivative.IsMetricCompatible E _ _ H _ I M _ _ E _ _
      (TangentSpace I : M → Type _) _ targetNorm _ _ (LeviCivita g) _ _ _ _ := by
    apply (CovariantDerivative.isMetricCompatible_iff _).mpr
    intro y X σ τ _ hσ hτ
    exact (LeviCivita_isMetricCompatible g).apply hσ hτ (X y)
  have hcov : cov.IsMetricCompatible :=
    @CovariantDerivative.IsMetricCompatible.exteriorPower E _ _ _ H _ I M _ _ _ _
      E _ _ _ (TangentSpace I : M → Type _) _ targetNorm targetInner
      TangentSpace.fiberBundle TangentSpace.vectorBundle inferInstance inferInstance
      (LeviCivita g) hc k
  let : ContMDiffCovariantDerivative (LeviCivita g) ∞ := LeviCivita_isContMDiff g
  let : ContMDiffCovariantDerivative cov ∞ :=
    @CovariantDerivative.exteriorPower_contMDiff E _ _ _ H _ I M _ _ _ _ E _ _ _
      (TangentSpace I : M → Type _) _ targetNorm targetInner
      TangentSpace.fiberBundle TangentSpace.vectorBundle inferInstance
      (LeviCivita g) (LeviCivita_isContMDiff g) k
  let W : Cₛ^∞⟮I; ⋀[ℝ]^k E, fun y : M => ⋀[ℝ]^k (TangentSpace I y)⟯ :=
    ⟨fun y => exteriorPower.ιMulti ℝ k (fun a => gradFun g (u a) y), fun y =>
      Bundle.ExteriorPower.contMDiffAt_ιMulti E (TangentSpace I : M → Type _) k ∞
        (fun a => gradFun g (u a)) (fun a => gradFun_contMDiff_total g (hu a) y)⟩
  have hW (y : M) : W y = exteriorPower.ιMulti ℝ k (fun a => gradFun g (u a) y) := rfl
  let B := smoothOrthoFrameBasis g x
  have hB (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (B i) (B j) = if i = j then 1 else 0 := by
    simpa only [B, smoothOrthoFrameBasis_apply] using
      smoothOrthoFrame_orthonormal_at_center g x i j
  let q : M → ℝ := fun y =>
    letI : NormedSpace ℝ (TangentSpace I y) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I y →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I y →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) y)‖
  have hq (y : M) : ‖W y‖ = q y := norm_exterior_gradient_eq_norm_exterior_mfderiv g u y
  have hfun : (fun y => inner ℝ (W y) (W y)) = fun y => q y ^ 2 := by
    funext y
    rw [real_inner_self_eq_norm_sq, hq]
  have hKato := normGradSqFun_inner_self_le_sum_covariantDerivative
    g cov hcov (fun y => W y) W.mdifferentiableAt B hB
  have henergy := sum_norm_exterior_gradient_derivative_sq_le g u hu x B hB hL0 hL
  rw [hfun, hq] at hKato
  change normGradSqFun g (fun y => q y ^ 2) x ≤ _
  apply hKato.trans
  calc
    _ ≤ 4 * q x ^ 2 * (L ^ (2 * (k - 1)) * (k : ℝ) *
        ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)) :=
      mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = _ := by ring
end DifferentialGeometry
