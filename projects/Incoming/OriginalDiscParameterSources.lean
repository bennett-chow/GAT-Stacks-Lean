/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscParameter
import OriginalDiscFrameSources

/-! # Continuity and derivatives of normalized planar disc means -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The parameters may include a closed radial constraint. -/
def nativeDiscContinuityContract : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] (U : Set X) (F : X → ℂ → ℝ),
    ContinuousOn (Function.uncurry F) (U ×ˢ closedBall 0 1) →
    ContinuousOn (fun p => nativeDiscMean (F p)) U

/-- All evaluations use the same area weight on the closed disc. -/
def nativeDiscDerivativeContract : Prop :=
  ∀ (U : Set ℝ) (F D : ℝ → ℂ → ℝ), IsOpen U →
    ContinuousOn (Function.uncurry F) (U ×ˢ closedBall 0 1) →
    ContinuousOn (Function.uncurry D) (U ×ˢ closedBall 0 1) →
    (∀ x ∈ U, ∀ z ∈ closedBall (0 : ℂ) 1, HasDerivAt (fun s => F s z) (D x z) x) →
    ∀ x ∈ U, HasDerivAt (fun s => nativeDiscMean (F s)) (nativeDiscMean (D x)) x

open Real

private theorem circle_in_disc (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    circleMap 0 r θ ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hr.1]
  exact hr.2

private theorem weighted_mean_cont {X : Type*} [TopologicalSpace X] (U : Set X)
    (F : X → ℂ → ℝ) (h : ContinuousOn (Function.uncurry F) (U ×ˢ closedBall 0 1)) :
    ContinuousOn (fun p : X × ℝ => 2 * p.2 * circleAverage (F p.1) 0 p.2)
      (U ×ˢ Icc 0 1) := by
  let Y := U ×ˢ Icc (0 : ℝ) 1
  let f := fun (p : Y) (θ : ℝ) => F p.val.1 (circleMap 0 p.val.2 θ)
  have hc : Continuous (Function.uncurry f) := by
    refine h.comp_continuous
      (f := fun p : Y × ℝ => (p.1.val.1, circleMap 0 p.1.val.2 p.2)) ?_ ?_
    · fun_prop [circleMap]
    · intro p
      exact ⟨p.1.property.1, circle_in_disc _ p.1.property.2 _⟩
  apply ContinuousOn.mul (continuous_const.mul continuous_snd).continuousOn
  rw [continuousOn_iff_continuous_domRestrict]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 (2 * π)).const_smul ((2 * π)⁻¹)

/-- Restrict the radius to the unit interval when applying the
continuous parameter integral. The integral itself is unchanged. -/
theorem native_disc_continuity : nativeDiscContinuityContract := by
  intro X _ U F h
  let r := fun s : ℝ => (projIcc 0 1 zero_le_one s : ℝ)
  let f := fun (p : U) s => 2 * r s * circleAverage (F p.val) 0 (r s)
  have hc : Continuous (Function.uncurry f) := by
    refine (weighted_mean_cont U F h).comp_continuous
      (f := fun p : U × ℝ => (p.1.val, r p.2)) ?_ ?_
    · unfold r
      fun_prop
    · intro p
      exact ⟨p.1.property, Subtype.property _⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 1).congr ?_
  intro p
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  change 2 * r s * circleAverage (F p.val) 0 (r s) =
    2 * s * circleAverage (F p.val) 0 s
  rw [show r s = s by unfold r; rw [projIcc_of_mem zero_le_one hs]]

private theorem angle_cont (U : Set ℝ) (F : ℝ → ℂ → ℝ)
    (h : ContinuousOn (Function.uncurry F) (U ×ˢ closedBall 0 1))
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun p : ℝ × ℝ => F p.1 (circleMap 0 r p.2)) (U ×ˢ Icc 0 (2 * π)) :=
  h.comp (continuous_fst.prodMk ((continuous_circleMap 0 r).comp continuous_snd)).continuousOn
    (fun _ hp => ⟨hp.1, circle_in_disc r hr _⟩)

/-- Use the original 2r weight, with the derivative bound for
the second integration obtained on its own compact product. -/
theorem native_disc_derivative : nativeDiscDerivativeContract := by
  intro U F D ho hf hd h x hx
  refine native_disc_parameter U 0 1
    (fun t r => 2 * r * circleAverage (F t) 0 r)
    (fun t r => 2 * r * circleAverage (D t) 0 r) ho zero_le_one
    (weighted_mean_cont U F hf) (weighted_mean_cont U D hd) ?_ x hx
  intro y hy r hr
  have ha := native_disc_parameter U 0 (2 * π)
    (fun t θ => F t (circleMap 0 r θ)) (fun t θ => D t (circleMap 0 r θ)) ho
    two_pi_pos.le (angle_cont U F hf r hr) (angle_cont U D hd r hr)
    (fun t ht θ _ => h t ht _ (circle_in_disc r hr θ)) y hy
  exact (ha.const_mul ((2 * π)⁻¹)).const_mul (2 * r)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_continuity))
run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_derivative))

end DifferentialGeometry.PDE.RicciFlow
end
