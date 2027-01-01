/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.Interpolation
import DifferentialGeometry.Analysis.Schauder.Holder.LocalDerivativeLimit
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-! # Local convergence of gradients to the classical derivative of the limit -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Schauder

theorem contDiffOn_and_fderiv_convergence_of_interior_holder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {c : E} {r : ℝ}
    {f : ℕ → E → F} {g : E → F} {α : ℝ≥0} (hα : 0 < α)
    (hf : ∀ s, ∀ x ∈ ball c r, DifferentiableAt ℝ (f s) x)
    (hH : ∀ K : Set E, IsCompact K → K ⊆ ball c r → ∃ C, ∀ s, HolderOnWith C α (fderiv ℝ (f s)) K)
    (hc : ∀ K : Set E, IsCompact K → K ⊆ ball c r → TendstoUniformlyOn f g atTop K) :
    ContDiffOn ℝ 1 g (ball c r) ∧ ∀ K : Set E, IsCompact K → K ⊆ ball c r →
      TendstoUniformlyOn (fun s => fderiv ℝ (f s)) (fderiv ℝ g) atTop K := by
  have hlocal (ρ : ℝ) (hρ : ρ < r) :
      (∀ x ∈ ball c ρ, DifferentiableAt ℝ g x) ∧ ContinuousOn (fderiv ℝ g) (ball c ρ) ∧
        TendstoUniformlyOn (fun s => fderiv ℝ (f s)) (fderiv ℝ g) atTop (ball c ρ) := by
    obtain ⟨R, hρR, hRr⟩ := exists_between hρ
    have hK := isCompact_closedBall c R
    have hKr : closedBall c R ⊆ ball c r := closedBall_subset_ball hRr
    have hconv := (hc _ hK hKr).mono ball_subset_closedBall
    obtain ⟨C, hC⟩ := hH _ hK hKr
    have hCb s := (hC s).mono (ball_subset_closedBall (x := c) (ε := R))
    have hfR s x (hx : x ∈ ball c R) := hf s x (hKr (ball_subset_closedBall hx))
    have hd := differentiableOn_ball_of_tendstoUniformlyOn_of_holder_fderiv hα hfR hCb hconv
    have hD := tendstoUniformlyOn_fderiv_ball_of_holderOnWith hρR hα hfR hCb hconv
    have hρR' := ball_subset_ball (x := c) hρR.le
    have hH' := holderOnWith_of_tendsto (Eventually.of_forall fun s => (hCb s).mono hρR')
      (fun _ hx => hD.tendsto_at hx)
    exact ⟨fun x hx => hd.differentiableAt (isOpen_ball.mem_nhds (hρR' hx)),
      hH'.continuousOn hα, hD⟩
  constructor
  · intro x hx
    obtain ⟨ρ, hxρ, hρr⟩ := exists_between (mem_ball.mp hx)
    obtain ⟨hd, hc', _⟩ := hlocal ρ hρr
    apply ContDiffAt.contDiffWithinAt
    exact contDiffAt_one_iff.mpr ⟨fderiv ℝ g, ball c ρ, isOpen_ball.mem_nhds (mem_ball.mpr hxρ),
      hc', fun y hy => (hd y hy).hasFDerivAt⟩
  · intro K hK hKU
    obtain ⟨ρ, hρ, hKρ⟩ := exists_lt_subset_ball hK.isClosed hKU
    exact (hlocal ρ hρ).2.2.mono hKρ

end DifferentialGeometry.HarmonicRadius
