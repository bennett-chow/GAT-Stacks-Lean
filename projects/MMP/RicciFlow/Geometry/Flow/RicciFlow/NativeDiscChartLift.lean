/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOverlap

/-! # Quantitative inverse on the original sheet -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Lift an inverse from a coordinate domain to the original
sheet and keep its coordinate differential and exact range. -/
def nativeDiscChartLiftContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (y : X → E) (x : X) (T : OpenPartialHomeomorph X E) (D : E ≃L[ℂ] E)
    (r R : ℝ) (B : OpenPartialHomeomorph E E),
    x ∈ T.source → 0 < r → 0 < R → ball (T x) r ⊆ T.target →
    nativeDiscInverse (y ∘ T.symm) (T x) D r R B →
    let I := T.symm ∘ B.symm
    ContinuousOn I (ball (y x) R) ∧ (∀ w ∈ ball (y x) R, y (I w) = w) ∧
    (∀ᶠ a in 𝓝 x, I (y a) = a) ∧
    (∀ w ∈ ball (y x) R, I w ∈ T.source ∧ T (I w) ∈ ball (T x) r) ∧
    AnalyticOnNhd ℂ (T ∘ I) (ball (y x) R) ∧
    HasFDerivAt (T ∘ I) (D.symm : E →L[ℂ] E) (y x)

/-- On the image ball the coordinate expression of the lift
agrees on a neighborhood with the analytic inverse. -/
theorem native_disc_chart_lift : nativeDiscChartLiftContract := by
  intro X E _ _ _ y x T D r R B hx hr hR ht hb I
  obtain ⟨hf, hs, him, _, ha, hd⟩ := hb
  have he : (y ∘ T.symm) (T x) = y x := by rw [Function.comp_apply, T.left_inv hx]
  rw [he] at him hd
  have hw (w : E) (h : w ∈ ball (y x) R) : B.symm w ∈ ball (T x) r := by
    rw [← hs]
    exact B.map_target (him (ball_subset_closedBall h))
  have hcoord : EqOn B.symm (T ∘ I) (ball (y x) R) := by
    intro w h
    exact (T.right_inv (ht (hw w h))).symm
  refine ⟨T.symm.continuousOn.comp
    (B.symm.continuousOn.mono (ball_subset_closedBall.trans him))
    (fun w h => ht (hw w h)), ?_, ?_, ?_, ?_, ?_⟩
  · intro w h
    have hi := B.right_inv (him (ball_subset_closedBall h))
    rw [hf] at hi
    exact hi
  · have hmem : ∀ᶠ a in 𝓝 x, T a ∈ ball (T x) r :=
      (T.continuousAt hx).eventually (ball_mem_nhds _ hr)
    filter_upwards [hmem, T.open_source.mem_nhds hx] with a ha' ha''
    have hba : T a ∈ B.source := by rwa [hs]
    have hleft := B.left_inv hba
    rw [hf, Function.comp_apply, T.left_inv ha''] at hleft
    exact (congrArg T.symm hleft).trans (T.left_inv ha'')
  · intro w h
    have heq : T (I w) = B.symm w := (hcoord h).symm
    exact ⟨T.map_target (ht (hw w h)), heq.symm ▸ hw w h⟩
  · exact (ha.mono (ball_subset_closedBall.trans him)).congr isOpen_ball hcoord
  · apply hd.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (y x) hR] with w h
    exact (hcoord h).symm

end DifferentialGeometry.PDE.RicciFlow
end
