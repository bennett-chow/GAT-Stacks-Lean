/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HarmonicGradientExterior
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.ExteriorAction
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.ExteriorCrossTerms
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientRoughLaplacian
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientDerivativeEnergy

/-! Actual harmonic gradient exterior Laplacian and Hessian energy. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry
open Geometry.Connection Geometry.Operator Geometry.Curvature Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The original harmonic gradient wedge satisfies the Ricci and Hessian lower bound,
including a zero wedge with the canonical zero normalization. -/
theorem inner_rawBundleConnLap_exterior_gradient_normalized_ge
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {k : ℕ} (u : Fin k → M → ℝ) (hu : ∀ a, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u a))
    {U : Set M} (hU : IsOpen U)
    (hharm : ∀ a, ∀ y ∈ U, laplacian (LeviCivita g) g (u a) y = 0) {x : M} (hx : x ∈ U)
    (B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    {L κ : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (hRic : ∀ v : TangentSpace I x, -κ * g.inner x v v ≤ ricciTensor g x v v) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI targetNorm : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun y =>
      instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
    letI : ∀ y : M, SeminormedAddCommGroup (TangentSpace I y) := fun y =>
      (targetNorm y).toSeminormedAddCommGroup
    letI targetInner : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := fun y =>
      Bundle.instInnerProductSpaceReal y
    letI : ∀ y : M, FiniteDimensional ℝ (TangentSpace I y) := fun _ => inferInstance
    letI := Bundle.ExteriorPower.totalSpaceTopology E (TangentSpace I : M → Type _) k
    letI := Bundle.ExteriorPower.fiberBundle E (TangentSpace I : M → Type _) k
    letI := Bundle.ExteriorPower.vector_bundle E (TangentSpace I : M → Type _) k
    let W := exteriorPower.ιMulti ℝ k (fun a => gradFun g (u a) x);
    -(k : ℝ) * κ * ‖W‖ -
        L ^ (k - 2) * (k : ℝ) * ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x) ≤
      inner ℝ (rawBundleConnLap (F := ⋀[ℝ]^k E)
      (V := fun y => ⋀[ℝ]^k (TangentSpace I y)) g
      (@CovariantDerivative.exteriorPower E _ _ _ H _ I M _ _ _ _ E _ _ _
        (TangentSpace I : M → Type _) _ targetNorm targetInner
        TangentSpace.fiberBundle _ _ (LeviCivita g) k)
      (fun y => exteriorPower.ιMulti ℝ k (fun a => gradFun g (u a) y)) x) (‖W‖⁻¹ • W) := by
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
  dsimp only
  let v : Fin k → TangentSpace I x := fun a => gradFun g (u a) x
  let w : Fin (Module.finrank ℝ E) → Fin k → TangentSpace I x :=
    fun j a => LeviCivita g (gradFun g (u a)) x (B j)
  let W := exteriorPower.ιMulti ℝ k v
  let C := ∑ j, ∑ a, ∑ b ∈ Finset.univ.erase a,
    exteriorPower.ιMulti ℝ k (Function.update (Function.update v a (w j a)) b (w j b))
  have hv (a : Fin k) : ‖v a‖ ≤ L := hL a
  have henergy (a : Fin k) : (∑ j, ‖w j a‖ ^ 2) =
      normSq0S g x 2 (hessTensorAt g (u a) x) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact sum_inner_cov_gradient_eq_normSq_hessian g (hu a) x B hB
  have hC : ‖C‖ ≤ L ^ (k - 2) * (k : ℝ) *
      ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x) := by
    calc
      _ ≤ ∑ j, ‖∑ a, ∑ b ∈ Finset.univ.erase a,
          exteriorPower.ιMulti ℝ k
            (Function.update (Function.update v a (w j a)) b (w j b))‖ := norm_sum_le _ _
      _ ≤ ∑ j, L ^ (k - 2) * (k : ℝ) * ∑ a, ‖w j a‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => exteriorPower.norm_sum_ιMulti_update_two_le v (w j) hL0 hv
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [henergy]
  have hn : ‖‖W‖⁻¹ • W‖ ≤ 1 := by
    by_cases hW : W = 0
    · simp [hW]
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hW)]
  have hCI : -(L ^ (k - 2) * (k : ℝ) *
      ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x)) ≤ inner ℝ C (‖W‖⁻¹ • W) := by
    have hh := (abs_real_inner_le_norm C (‖W‖⁻¹ • W)).trans
      ((mul_le_of_le_one_right (norm_nonneg C) hn).trans hC)
    exact (abs_le.mp hh).1
  have hi (v z : TangentSpace I x) :
      inner ℝ (ricciSharp g x v) z = ricciTensor g x v z := inner_ricciSharp g x v z
  have hTs : (ricciSharp g x).toLinearMap.IsSymmetric := by
    intro v z
    calc
      _ = ricciTensor g x v z := hi v z
      _ = ricciTensor g x z v := ricciTensor_symm g x v z
      _ = inner ℝ (ricciSharp g x z) v := (hi z v).symm
      _ = _ := real_inner_comm _ _
  have hT (z : TangentSpace I x) : -κ * ‖z‖ ^ 2 ≤ inner ℝ (ricciSharp g x z) z := by
    rw [hi, ← real_inner_self_eq_norm_sq]
    exact hRic z
  have hR := exteriorPower.inner_sum_ιMulti_update_normalized_ge v
    (ricciSharp g x).toLinearMap hTs hT
  rw [rawBundleConnLap_exterior_gradient_of_harmonicOn g u hu hU hharm hx B hB, inner_add_left]
  exact (add_le_add hR hCI)
end DifferentialGeometry
