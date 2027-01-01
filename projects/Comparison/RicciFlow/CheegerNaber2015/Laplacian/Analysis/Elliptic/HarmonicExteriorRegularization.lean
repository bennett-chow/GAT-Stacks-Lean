/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.BundleNormRegularization
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExteriorRicciBound
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExteriorNorm
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.ExteriorPower
import DifferentialGeometry.Geometry.Metric.ExteriorPowerRiemannian

/-! Positive regularizations of actual harmonic gradient exterior norms. -/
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
/-- The original harmonic gradient wedge satisfies the Ricci and Hessian lower bound,
including zeros through every positive norm regularization. -/
theorem laplacian_regularized_harmonic_exterior_ge
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {k : ℕ} (u : Fin k → M → ℝ) (hu : ∀ a, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u a))
    {U : Set M} (hU : IsOpen U)
    (hharm : ∀ a, ∀ y ∈ U, laplacian (LeviCivita g) g (u a) y = 0) {x : M} (hx : x ∈ U)
    {L κ ε : ℝ} (hL0 : 0 ≤ L) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hL : ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (hRic : ∀ v : TangentSpace I x, -κ * g.inner x v v ≤ ricciTensor g x v v) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
      instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
    letI : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) := fun y =>
      (targetNorm y).toSeminormedAddCommGroup
    letI : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := fun y =>
      Bundle.instInnerProductSpaceReal y
    letI : ∀ y : M, FiniteDimensional ℝ (TangentSpace I y) := fun _ => inferInstance
    letI := Bundle.ExteriorPower.totalSpaceTopology E (TangentSpace I : M → Type _) k
    letI := Bundle.ExteriorPower.fiberBundle E (TangentSpace I : M → Type _) k
    letI := Bundle.ExteriorPower.vector_bundle E (TangentSpace I : M → Type _) k
    let W := exteriorPower.ιMulti ℝ k (fun a => gradFun g (u a) x);
    -(k : ℝ) * κ * ‖W‖ -
        L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x) ≤
      laplacian (LeviCivita g) g
        (fun y => Real.sqrt (ε + ‖exteriorPower.ιMulti ℝ k
          (fun a => gradFun g (u a) y)‖ ^ 2)) x := by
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
  let b := (k : ℝ) * κ * ‖W x‖ +
    L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)
  have hb : 0 ≤ b := add_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hκ) (norm_nonneg _))
    (mul_nonneg (mul_nonneg (pow_nonneg hL0 _) (Nat.cast_nonneg k))
      (Finset.sum_nonneg (fun a _ => normSq0S_nonneg g x 2 _)))
  have hforce := inner_rawBundleConnLap_exterior_gradient_normalized_ge
    g u hu hU hharm hx B hB hL0 hL hRic
  have hforce' : -b ≤ inner ℝ (rawBundleConnLap g cov (fun y => W y) x)
      (‖W x‖⁻¹ • W x) := by
    simp only [b, hW, neg_add]
    simpa only [neg_mul, sub_eq_add_neg] using hforce
  have h := laplacian_regularized_bundle_norm_ge g cov hcov W
    (BoundarylessManifold.isInteriorPoint (I := I) (x := x)) hb hε hforce'
  simpa only [b, hW, neg_add, neg_mul, sub_eq_add_neg] using h
end DifferentialGeometry
