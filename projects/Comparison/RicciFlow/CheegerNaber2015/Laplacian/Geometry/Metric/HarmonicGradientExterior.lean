/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Connection.ExteriorLaplacian
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.LocalGradientRoughLaplacian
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
/-- The actual gradient wedge has the Ricci slots and the original mixed Hessian derivatives. -/
theorem rawBundleConnLap_exterior_gradient_of_harmonicOn
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {k : ℕ} (u : Fin k → M → ℝ) (hu : ∀ a, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u a))
    {U : Set M} (hU : IsOpen U)
    (hharm : ∀ a, ∀ y ∈ U, laplacian (LeviCivita g) g (u a) y = 0) {x : M} (hx : x ∈ U)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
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
    rawBundleConnLap (F := ⋀[ℝ]^k E)
      (V := fun y => ⋀[ℝ]^k (TangentSpace I y)) g
      (@CovariantDerivative.exteriorPower E _ _ _ H _ I M _ _ _ _ E _ _ _
        (TangentSpace I : M → Type _) _ targetNorm targetInner
        TangentSpace.fiberBundle _ _ (LeviCivita g) k)
      (fun y => exteriorPower.ιMulti ℝ k (fun a => gradFun g (u a) y)) x =
      (∑ a, exteriorPower.ιMulti ℝ k
        (Function.update (fun i => gradFun g (u i) x) a
          (ricciSharp g x (gradFun g (u a) x)))) +
      ∑ j, ∑ a, ∑ b ∈ Finset.univ.erase a, exteriorPower.ιMulti ℝ k
        (Function.update (Function.update (fun i => gradFun g (u i) x) a
          (LeviCivita g (gradFun g (u a)) x (e j)))
          b (LeviCivita g (gradFun g (u b)) x (e j))) := by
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
  have hY (a : Fin k) : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (gradFun g (u a))) :=
    (gradFun_contMDiff_total g (hu a)).of_le (by simp)
  have hh := @rawBundleConnLap_exteriorPower_ιMulti E _ _ _ H _ I M _ _ _ _
    E _ _ _ (TangentSpace I : M → Type _) _ targetNorm targetInner
    TangentSpace.fiberBundle TangentSpace.vectorBundle inferInstance
    g (LeviCivita g) (LeviCivita_isContMDiff g) k
    (fun a => gradFun g (u a)) x (fun a => hY a x) e he
  simpa only [rawBundleConnLap_gradient_eq_ricciSharp_of_harmonicOn g (hu _) hU (hharm _) hx]
    using hh
end DifferentialGeometry
