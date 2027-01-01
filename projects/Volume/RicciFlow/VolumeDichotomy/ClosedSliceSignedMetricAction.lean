/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedParallelFieldAction
import RicciFlow.VolumeDichotomy.ClosedSliceSignedRealAction

/-! # Metric preservation for the actual selected-slice signed action -/
noncomputable section
open Set Function Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The genuine complete signed action also preserves the full restricted
Riemannian metric and its intrinsic distance when the delivered Hessian vanishes.
No equality with the ambient support-slice distance is asserted. -/
theorem closedSlice_signed_metric_action_of_ambient_orbit_closure {I : Set ℝ}
    (F : MetricFlow.{u} I) (t : I) (V : Opens (SliceManifold F t 4)) (w : V → ℝ)
    (sw : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ w) :
    let g' := (SliceManifold.metric F t 4).restrictOpen V
    let m (x : V) := SliceManifold.toSlice (F := F) t.2 x.val
    (∀ x, normGradSqFun g' w x = 1) → (∀ x, hessTensorAt g' w x = 0) →
    (∀ (γ : ℝ → V) (J : Set ℝ), IsOpen J → IsPreconnected J →
      IsMIntegralCurveOn γ (gradientFun g' w) J → ∀ q ∈ J,
        closure ((m ∘ γ) '' J) ⊆ range m) →
    ∃ φ : ℝ → V → V, ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (uncurry φ) ∧
      (∀ x, φ 0 x = x) ∧ (∀ a b x, φ a (φ b x) = φ (a + b) x) ∧
      (∀ x, IsMIntegralCurve (fun a => φ a x) (gradientFun g' w)) ∧
      (∀ a x, w (φ a x) = w x + a) ∧
      (∀ a x, ∀ v z : TangentSpace (𝓡 4) x,
        g'.inner (φ a x) (mfderiv (𝓡 4) (𝓡 4) (φ a) x v)
          (mfderiv (𝓡 4) (𝓡 4) (φ a) x z) = g'.inner x v z) ∧
      ∀ a x y, riemannianEDistOf g' (φ a x) (φ a y) = riemannianEDistOf g' x y := by
  intro g' m unit hess close
  obtain ⟨φ,smooth,atZero,add,curves,height⟩ :=
    closedSlice_signed_real_action_of_ambient_orbit_closure F t V w sw unit close
  exact ⟨φ,smooth,atZero,add,curves,height,
    complete_gradient_family_preserves_metric_of_hessian_zero g' w sw φ atZero curves hess,
    smooth_gradient_action_preserves_intrinsic_edist_of_hessian_zero
      g' w sw φ smooth atZero add curves hess⟩

end RicciFlow.VolumeDichotomy
