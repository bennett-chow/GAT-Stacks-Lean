/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSliceSignedPythagoras
import RicciFlow.VolumeDichotomy.ClosedGradientActionCompletion

/-! # Completion of the same selected signed slice

Density and equality of ambient and intrinsic distances are explicit inputs.
The orbit-closure hypothesis is precisely the existing conditional completeness
producer; the factor is the actual zero section of the same signed height.
-/
noncomputable section
open Set Function Manifold TopologicalSpace DifferentialGeometry UniformSpace
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Topology.Morse
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Complete the actual zero section, retaining agreement at every point of
the chosen atlas and the literal height as the real coordinate. -/
theorem closedSlice_signed_completion_of_ambient_orbit_closure {I : Set ℝ}
    (F₀ : MetricFlow.{u} I) (t : I) (V : Opens (SliceManifold F₀ t 4)) (w : V → ℝ)
    (sw : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ w) :
    let g' := (SliceManifold.metric F₀ t 4).restrictOpen V
    let m (x : V) := SliceManifold.toSlice (F := F₀) t.2 x.val
    let hm : Topology.IsEmbedding m :=
      (SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := F₀) t.2
        (by decide : 4 ≠ 0)).isEmbedding.comp V.isOpen.isOpenEmbedding_subtypeVal.isEmbedding
    (∀ x, normGradSqFun g' w x = 1) → (∀ x, hessTensorAt g' w x = 0) →
    (∀ (γ : ℝ → V) (J : Set ℝ), IsOpen J → IsPreconnected J →
      IsMIntegralCurveOn γ (gradientFun g' w) J → ∀ q ∈ J, closure ((m ∘ γ) '' J) ⊆ range m) →
    DenseRange m → (∀ x y, edist (m x) (m y) = riemannianEDistOf g' x y) →
    let : MetricSpace {x : V // w x = 0} := signedZeroSectionMetric w m hm
    ∃ φ : ℝ → V → V, ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (uncurry φ) ∧
      (∀ x, φ 0 x = x) ∧ (∀ a b x, φ a (φ b x) = φ (a + b) x) ∧
      (∀ x, IsMIntegralCurve (fun a => φ a x) (gradientFun g' w)) ∧
      (∀ a x, w (φ a x) = w x + a) ∧
      ∃ e : WithLp 2 (Completion {x : V // w x = 0} × ℝ) ≃ᵢ F₀.Slice t,
        (∀ (y : {x : V // w x = 0}) a,
          e (WithLp.toLp 2 ((y : Completion {x : V // w x = 0}),a)) = m (φ a y.val)) ∧
        ∀ x : V, ∃ y : {x : V // w x = 0}, y.val = φ (-w x) x ∧
          e (WithLp.toLp 2 ((y : Completion {x : V // w x = 0}),w x)) = m x := by
  intro g' m hm unit hess close dense exactDistance
  obtain ⟨φ,smooth,atZero,add,curves,height,pythagoras⟩ :=
    closedSlice_signed_pythagorean_action_of_ambient_orbit_closure F₀ t V w sw unit hess close
  let : MetricSpace {x : V // w x = 0} := signedZeroSectionMetric w m hm
  refine ⟨φ,smooth,atZero,add,curves,height,?_⟩
  apply exists_signed_action_completion w φ m hm dense atZero add height
  intro y z a c
  simpa only [exactDistance] using pythagoras y z a c

end RicciFlow.VolumeDichotomy
