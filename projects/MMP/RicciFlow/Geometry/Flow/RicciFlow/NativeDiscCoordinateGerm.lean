/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscReference

/-! # Recenter the actual analytic lift -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- A lift based at x and the lift based at its value a have
the same germ after recentering. Compare their derivatives
through the actual transition at the lifted point. -/
def nativeDiscCoordinateGermContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : X → ℝ) (y : X → E) (I : X → E → X) (S : X → OpenPartialHomeomorph X E),
    nativeDiscLifts R y I → ∀ x w, w ∈ ball (y x) (2 * R x) →
    let a := I x w
    let Z := fun p => S p ∘ I p
    let τ := S a ∘ (S x).symm
    a ∈ (S x).source → DifferentiableAt ℂ (Z x) w →
    DifferentiableAt ℂ τ (S x a) →
    y a = w ∧ I a =ᶠ[𝓝 w] I x ∧ Z a =ᶠ[𝓝 w] τ ∘ Z x ∧
    ∀ v, fderiv ℂ (Z a) (y a) v = fderiv ℂ τ (S x a) (fderiv ℂ (Z x) w v)

/-- The old lift lands near a, where the new lift is a left
inverse of y. The coordinate transition is used only on this
neighborhood, so the partial chart inverse is legitimate. -/
theorem native_disc_coordinate_germ : nativeDiscCoordinateGermContract := by
  intro X E _ _ _ R y I S hl x w hw a Z τ ha hz ht
  have h := hl.2.2.2
  have hc : ContinuousAt (I x) w := (h x).1.continuousAt (isOpen_ball.mem_nhds hw)
  have hy : y a = w := (h x).2.1 w hw
  have hi : I a =ᶠ[𝓝 w] I x := by
    filter_upwards [hc.eventually (h a).2.2, isOpen_ball.mem_nhds hw] with z he hmem
    rw [(h x).2.1 z hmem] at he
    exact he
  have he : Z a =ᶠ[𝓝 w] τ ∘ Z x := by
    filter_upwards [hi, hc.eventually ((S x).open_source.mem_nhds ha)] with z h₁ h₂
    change S a (I a z) = S a ((S x).symm (S x (I x z)))
    rw [h₁, (S x).left_inv h₂]
  refine ⟨hy, hi, he, ?_⟩
  intro v
  have ht' : DifferentiableAt ℂ τ (Z x w) := ht
  rw [hy, he.fderiv_eq, fderiv_comp w ht' hz]
  rfl

end DifferentialGeometry.PDE.RicciFlow
end
