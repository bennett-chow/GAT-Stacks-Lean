/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCoordinateGerm
import OriginalDiscReferenceSources

/-! # Compatible potentials on the original charts -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Compatibility is stated entirely on the original charts,
before any lift or projected direction is selected. -/
def nativeDiscOverlapData {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (S : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (f : X → ℝ → E → ℝ) (b F : ℝ) : Prop :=
  (∀ x, ContinuousOn (Function.uncurry (f x)) (Icc 0 b ×ˢ U x) ∧
    ∀ t ∈ Icc 0 b, ∀ p ∈ U x, |f x t p| ≤ F ∧ ContDiffAt ℝ 2 (f x t) p) ∧
  ∀ x a, a ∈ (S x).source → S x a ∈ U x →
    let τ := S a ∘ (S x).symm
    DifferentiableAt ℂ τ (S x a) ∧ ∀ t ∈ Icc 0 b, ∀ v,
      nativeDiscLevi (f x t) (S x a) v =
        nativeDiscLevi (f a t) (S a a) (fderiv ℂ τ (S x a) v)

/-- Original chart compatibility supplies the harmonic
difference on neighboring projected discs. -/
def nativeDiscCoherentChartsContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (R : X → ℝ) (y : X → E) (I : X → E → X)
    (S : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (f : X → ℝ → E → ℝ) (b F : ℝ),
    nativeDiscLifts R y I →
    (∀ x, let W := ball (y x) (2 * R x)
          (∀ w ∈ W, I x w ∈ (S x).source ∧ S x (I x w) ∈ U x) ∧
          AnalyticOnNhd ℂ (S x ∘ I x) W) →
    nativeDiscOverlapData S U f b F →
    nativeDiscBranches R y (fun x t => f x t ∘ (S x ∘ I x)) b F

/-- Use the chart based at the actual lifted point to define
one common quadratic form in each projected direction. The
derivative law identifies it with the form in the old chart. -/
theorem native_disc_coherent_charts : nativeDiscCoherentChartsContract := by
  intro X E _ _ _ _ R y I S U f b F hl hw h
  let Z := fun x => S x ∘ I x
  let G := fun t a v => nativeDiscLevi (f a t) (S a a) (fderiv ℂ (Z a) (y a) v)
  apply native_disc_representatives R y I _ G b F hl
  · intro x
    have hc := (continuous_id.continuousOn (s := Icc 0 b)).prodMap (hw x).2.continuousOn
    exact (h.1 x).1.comp hc (fun p hp => ⟨hp.1, ((hw x).1 _ hp.2).2⟩)
  · intro x t ht w hw'
    obtain ⟨hs, hu⟩ := (hw x).1 w hw'
    obtain ⟨hbound, hc⟩ := (h.1 x).2 t ht _ hu
    have hz : AnalyticAt ℂ (Z x) w := (hw x).2 w hw'
    have h₂ : ContDiffAt ℂ 2 (Z x) w :=
      ((hw x).2.contDiffOn isOpen_ball.uniqueDiffOn).contDiffAt (isOpen_ball.mem_nhds hw')
    obtain ⟨hreg, he⟩ := native_disc_pullback (Z x) (f x t) w h₂ hc
    obtain ⟨hd, hlevi⟩ := h.2 x (I x w) hs hu
    have hdiff := (native_disc_coordinate_germ R y I S hl x w hw' hs
      hz.differentiableAt hd).2.2.2
    refine ⟨hbound, hreg, ?_⟩
    intro v
    refine (he v).trans ((hlevi t ht _).trans ?_)
    exact congrArg (nativeDiscLevi (f (I x w) t) (S (I x w) (I x w))) (hdiff v).symm

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_coherent_charts))

end DifferentialGeometry.PDE.RicciFlow
end
