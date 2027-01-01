/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSliceSignedMetricProduct
import RicciFlow.VolumeDichotomy.ClosedGradientActionPythagoras

/-! # Literal selected-slice Pythagoras for the same signed action -/
noncomputable section
open Set Function Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Topology.Morse
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- The same actual action supplied by the selected-slice product producer
has the full intrinsic L² distance law, with infinite distances retained. -/
theorem closedSlice_signed_pythagorean_action_of_ambient_orbit_closure {I : Set ℝ}
    (F₀ : MetricFlow.{u} I) (t : I) (V : Opens (SliceManifold F₀ t 4)) (w : V → ℝ)
    (sw : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ w) :
    let g' := (SliceManifold.metric F₀ t 4).restrictOpen V
    let m (x : V) := SliceManifold.toSlice (F := F₀) t.2 x.val
    (∀ x, normGradSqFun g' w x = 1) → (∀ x, hessTensorAt g' w x = 0) →
    (∀ (γ : ℝ → V) (J : Set ℝ), IsOpen J → IsPreconnected J →
      IsMIntegralCurveOn γ (gradientFun g' w) J → ∀ q ∈ J, closure ((m ∘ γ) '' J) ⊆ range m) →
    ∃ φ : ℝ → V → V, ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (uncurry φ) ∧
      (∀ x, φ 0 x = x) ∧ (∀ a b x, φ a (φ b x) = φ (a + b) x) ∧
      (∀ x, IsMIntegralCurve (fun a => φ a x) (gradientFun g' w)) ∧
      (∀ a x, w (φ a x) = w x + a) ∧
      ∀ (y z : LevelSetSpace (M := V) w 0) (a c : ℝ),
        riemannianEDistOf g' (φ a y.val) (φ c z.val) =
          ((riemannianEDistOf g' y.val z.val) ^ 2 + (edist a c) ^ 2) ^ (1 / 2 : ℝ) := by
  intro g' m unit hess close
  obtain ⟨φ,smooth,atZero,add,curves,height,_⟩ :=
    closedSlice_signed_metric_product_of_ambient_orbit_closure F₀ t V w sw unit hess close
  refine ⟨φ,smooth,atZero,add,curves,height,?_⟩
  exact complete_gradient_action_zero_level_pythagoras (I := 𝓡 4) (m := 3)
    (by simp) g' w sw φ smooth atZero add curves height unit hess

end RicciFlow.VolumeDichotomy
