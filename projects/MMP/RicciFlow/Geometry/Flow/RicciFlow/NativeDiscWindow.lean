/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscConstants

/-! # One fixed larger potential chart -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Local representatives can vary with the center. On a fixed
branch, differences from the nearby choices are harmonic. -/
def nativeDiscBranches {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (R : X → ℝ) (y : X → E) (f : X → ℝ → E → ℝ) (b F : ℝ) : Prop :=
  Continuous R ∧ (∀ x, 0 < R x) ∧ Continuous y ∧
  (∀ x, ContinuousOn (Function.uncurry (f x)) (Icc 0 b ×ˢ ball (y x) (2 * R x))) ∧
  (∀ x, ∀ t ∈ Icc 0 b, ∀ w ∈ ball (y x) (2 * R x), |f x t w| ≤ F) ∧
  ∀ x, ∀ᶠ a in 𝓝 x, ∀ t ∈ Icc 0 b, ∀ v : E, ‖v‖ ≤ R a →
    ∃ (h : ℂ → ℝ) (r : ℝ), 1 < r ∧ ContDiffOn ℝ 2 h (ball 0 r) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        f a t (y a + z • v) = f x t (y a + z • v) + h z ∧
        fderiv ℝ (fderiv ℝ h) z 1 1 + fderiv ℝ (fderiv ℝ h) z Complex.I Complex.I = 0

/-- An open constraint for the fixed larger chart includes the
entire closed disc at x, even at its prescribed radial boundary. -/
def nativeDiscWindowContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : X → ℝ) (y : X → E) (f : X → ℝ → E → ℝ) (b F : ℝ),
    nativeDiscBranches R y f b F → ∀ x,
    let S := {p : ℝ × X × E | p.1 ∈ Icc 0 b ∧ dist (y p.2.1) (y x) + ‖p.2.2‖ < 2 * R x}
    let g := fun (p : ℝ × X × E) (z : ℂ) => f x p.1 (y p.2.1 + z • p.2.2)
    ContinuousOn (Function.uncurry g) (S ×ˢ closedBall 0 1) ∧
    ∀ t ∈ Icc 0 b, ∀ v : E, ‖v‖ ≤ R x →
      ContinuousOn (g (t, x, v)) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, |g (t, x, v) z| ≤ F

private theorem window_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (y x v : E) (r : ℝ) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1)
    (hr : dist y x + ‖v‖ < r) : y + z • v ∈ ball x r := by
  have h : ‖z‖ ≤ 1 := by simpa using hz
  apply mem_ball.mpr
  calc
    dist (y + z • v) x ≤ dist (y + z • v) y + dist y x := dist_triangle _ y _
    _ = dist y x + ‖z‖ * ‖v‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, add_comm]
    _ ≤ dist y x + ‖v‖ :=
      add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) h) _
    _ < r := hr

/-- The single larger chart works jointly in clock, center, vector
and disc parameter, including equality at the smaller radius. -/
theorem native_disc_window : nativeDiscWindowContract := by
  intro X E _ _ _ R y f b F h x S g
  obtain ⟨_, hr, hy, hf, hF, _⟩ := h
  let j := fun p : (ℝ × X × E) × ℂ => (p.1.1, y p.1.2.1 + p.2 • p.1.2.2)
  have hj : Continuous j := by unfold j; fun_prop
  have hm : MapsTo j (S ×ˢ closedBall 0 1) (Icc 0 b ×ˢ ball (y x) (2 * R x)) :=
    fun _ hp => ⟨hp.1.1, window_mem _ _ _ _ _ hp.2 hp.1.2⟩
  have hc : ContinuousOn (Function.uncurry g) (S ×ˢ closedBall 0 1) :=
    (hf x).comp hj.continuousOn hm
  refine ⟨hc, ?_⟩
  intro t ht v hv
  have hx : (t, x, v) ∈ S :=
    ⟨ht, by simp only [dist_self]; linarith only [hr x, hv]⟩
  refine ⟨hc.comp (f := fun z : ℂ => ((t, x, v), z))
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hx, hz⟩), ?_⟩
  intro z hz
  exact hF x t ht _ (hm (show ((t, x, v), z) ∈ _ from ⟨hx, hz⟩)).2

end DifferentialGeometry.PDE.RicciFlow
end
