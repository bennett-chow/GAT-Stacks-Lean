/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedGradientActionProduct
import RicciFlow.VolumeDichotomy.ClosedSliceSignedRealAction

/-! # The orthogonal product on the actual selected smooth slice -/
noncomputable section
open Set Function Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- The actual complete signed gradient action identifies the open slice with
its zero level times the real line, with its induced orthogonal product metric.
All distances below are intrinsic to that open Riemannian slice. -/
theorem closedSlice_signed_metric_product_of_ambient_orbit_closure {I : Set ℝ}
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
    let N := LevelSetSpace (M := V) w 0
    ∃ cs : ChartedSpace (MorseModel 3) N,
      let _ := cs
      ∃ sm : IsManifold 𝓘(ℝ, MorseModel 3) ∞ N,
        let _ := sm
        ∃ h : SmoothRiemannianMetric 𝓘(ℝ, MorseModel 3) N,
          ∃ F : (N × ℝ) ≃ₘ⟮(𝓘(ℝ, MorseModel 3)).prod 𝓘(ℝ), 𝓡 4⟯ V,
            (∀ (y : N) (a : ℝ), F (y,a) = φ a y.val) ∧
            (∀ x, (F.symm x).2 = w x) ∧
            Diffeomorph.pullbackMetricCross g' F = h.prod (euclideanMetric (E := ℝ)) ∧
            (∀ (y z : N), riemannianEDistOf h y z = riemannianEDistOf g' y.val z.val) ∧
            (∀ (y z : N) (a c : ℝ), riemannianEDistOf g' (φ a y.val) (φ c z.val) =
              riemannianEDistOf (h.prod (euclideanMetric (E := ℝ))) (y,a) (z,c)) ∧
            ∀ (y z : N) (a c : ℝ),
              let d := riemannianEDistOf g' (φ a y.val) (φ c z.val)
              riemannianEDistOf g' y.val z.val ≤ d ∧ ENNReal.ofReal |a-c| ≤ d ∧
                d ≤ riemannianEDistOf g' y.val z.val + ENNReal.ofReal |a-c| := by
  intro g' m unit hess close
  obtain ⟨φ,smooth,atZero,add,curves,height⟩ :=
    closedSlice_signed_real_action_of_ambient_orbit_closure F₀ t V w sw unit close
  refine ⟨φ,smooth,atZero,add,curves,height,?_⟩
  exact exists_zero_level_metric_product_of_complete_gradient_action (I := 𝓡 4) (m := 3)
    (by simp) g' w sw φ smooth atZero add curves height unit hess

end RicciFlow.VolumeDichotomy
