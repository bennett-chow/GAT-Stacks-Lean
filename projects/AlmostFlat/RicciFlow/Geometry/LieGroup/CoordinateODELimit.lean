/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.CoordinateODEEstimate
import Mathlib.Topology.MetricSpace.Cauchy

/-! # Actual uniform limits of invariant ODE trajectories -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Manifold Set Metric
open scoped Topology Manifold ContDiff NNReal
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  {X : Type*}

/-- Uniformly Cauchy velocities give an actual uniform coordinate limit for
normalized group trajectories in one fixed coordinate ball. The actual ODE,
not an assumed continuity modulus of its solution operator, supplies stability. -/
theorem exists_uniform_coordinate_limit_of_invariant_odes
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (z₀ : Q) (R : ℝ) (C D M : ℝ≥0)
    (hC : ∀ z ∈ closedBall z₀ R, ‖coordinateInvariantFrame c z‖ ≤ C)
    (hD : ∀ z ∈ closedBall z₀ R, ‖fderiv ℝ (coordinateInvariantFrame c) z‖ ≤ D)
    (γ : ℕ → ℝ × X → G) (b : ℕ → ℝ × X → E) (A : Set X) (g : G)
    (hode : ∀ n, ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1,
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => γ n (s, x)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (mulInvariantVectorField (I := I)
            (show GroupLieAlgebra I G from b n (t, x)) (γ n (t, x)))))
    (hstay : ∀ n, ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1,
      c.symm (γ n (t, x)) ∈ closedBall z₀ R)
    (hzero : ∀ n, ∀ x ∈ A, γ n (0, x) = g)
    (hb : ∀ n, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ A, ‖b n q‖ ≤ M)
    (hbcauchy : UniformCauchySeqOn b atTop (Icc (0 : ℝ) 1 ×ˢ A)) :
    ∃ u : ℝ × X → Q,
      TendstoUniformlyOn (fun n q => c.symm (γ n q)) u atTop (Icc (0 : ℝ) 1 ×ˢ A) ∧
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ A, u q ∈ closedBall z₀ R) ∧
      ∀ x ∈ A, u (0, x) = c.symm g := by
  have hcauchy : UniformCauchySeqOn (fun n q => c.symm (γ n q)) atTop
      (Icc (0 : ℝ) 1 ×ˢ A) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have ht : Tendsto (fun a : ℝ => gronwallBound 0 (D * M) (C * a) 1)
        (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun a : ℝ => gronwallBound 0 (D * M) (C * a) 1) :=
        (gronwallBound_continuous_ε 0 (D * M) 1).comp
          (continuous_const.mul continuous_id)
      simpa only [mul_zero, gronwallBound_ε0_δ0] using hc.continuousAt.tendsto (x := 0)
    have hsmall : ∀ᶠ a : ℝ in 𝓝 0, gronwallBound 0 (D * M) (C * a) 1 < ε :=
      ht (gt_mem_nhds hε)
    obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp hsmall
    have hδ2 : 0 < δ / 2 := by positivity
    have hbound : gronwallBound 0 (D * M) (C * (δ / 2)) 1 < ε :=
      hsmall (by simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ2] using
        (show δ / 2 < δ by linarith))
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hbcauchy (δ / 2) hδ2
    refine ⟨N, fun m hm n hn q hq => ?_⟩
    have hest := dist_coordinates_le_of_invariant_odes c z₀ R C D M hC hD
      (hode m q.2 hq.2) (hode n q.2 hq.2) (hstay m q.2 hq.2) (hstay n q.2 hq.2)
      ((hzero m q.2 hq.2).trans (hzero n q.2 hq.2).symm)
      (fun t ht => hb n (t, q.2) ⟨ht, hq.2⟩)
      (fun t ht => by simpa only [dist_eq_norm] using
        (hN m hm n hn (t, q.2) ⟨ht, hq.2⟩).le) q.1 hq.1
    exact hest.trans_lt ((gronwallBound_mono le_rfl
      (mul_nonneg C.coe_nonneg hδ2.le) (mul_nonneg D.coe_nonneg M.coe_nonneg)
      hq.1.2).trans_lt hbound)
  let u : ℝ × X → Q := fun q => limUnder atTop (fun n => c.symm (γ n q))
  have hpoint (q : ℝ × X) (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ A) :
      Tendsto (fun n => c.symm (γ n q)) atTop (𝓝 (u q)) :=
    (hcauchy.cauchySeq hq).tendsto_limUnder
  refine ⟨u, hcauchy.tendstoUniformlyOn_of_tendsto hpoint, ?_, ?_⟩
  · intro q hq
    exact isClosed_closedBall.mem_of_tendsto (hpoint q hq)
      (Eventually.of_forall fun n => hstay n q.2 hq.2 q.1 hq.1)
  · intro x hx
    apply tendsto_nhds_unique (hpoint (0, x) ⟨by simp, hx⟩)
    simpa only [hzero _ x hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => c.symm g) atTop (𝓝 (c.symm g)))

end LieGroup
