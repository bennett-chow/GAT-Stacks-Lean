/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Cauchy

/-! # Stability and actual uniform limits of linearly controlled ODEs

State derivatives of the fixed operator field give the Lipschitz constant.
Only control values and their uniform Cauchy property enter the estimates.
-/

noncomputable section
open Filter Set Metric
open scoped Topology NNReal
namespace ParametricODE
variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Actual trajectories of one smooth operator field with close controls remain
close in a fixed state ball, with the standard forced Gronwall bound. -/
theorem dist_le_of_linear_control_odes
    (A : Q → E →L[ℝ] Q) (hA : Differentiable ℝ A)
    (z₀ : Q) (R : ℝ) (C D M : ℝ≥0)
    (hC : ∀ z ∈ closedBall z₀ R, ‖A z‖ ≤ C)
    (hD : ∀ z ∈ closedBall z₀ R, ‖fderiv ℝ A z‖ ≤ D)
    {u v : ℝ → Q} {b d : ℝ → E}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (A (u t) (b t)) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (A (v t) (d t)) t)
    (hustay : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ closedBall z₀ R)
    (hvstay : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ closedBall z₀ R)
    (hinit : u 0 = v 0)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ‖d t‖ ≤ M) {ε : ℝ}
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖b t - d t‖ ≤ ε) :
    ∀ t ∈ Icc (0 : ℝ) 1, dist (u t) (v t) ≤
      gronwallBound 0 (D * M) (C * ε) t := by
  have hLip : LipschitzOnWith D A (closedBall z₀ R) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z _ => hA z)
      hD (convex_closedBall z₀ R)
  have hlip (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      LipschitzOnWith (D * M) (fun z => A z (d t)) (closedBall z₀ R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    calc
      dist (A z (d t)) (A w (d t)) = ‖(A z - A w) (d t)‖ := by
        rw [dist_eq_norm, sub_apply]
      _ ≤ ‖A z - A w‖ * ‖d t‖ := (A z - A w).le_opNorm _
      _ ≤ ((D : ℝ) * dist z w) * M := mul_le_mul
        (by simpa only [dist_eq_norm] using hLip.dist_le_mul z hz w hw)
        (hd t ⟨ht.1, ht.2.le⟩) (norm_nonneg _) (mul_nonneg D.coe_nonneg dist_nonneg)
      _ = (D * M : ℝ≥0) * dist z w := by simp only [NNReal.coe_mul]; ring
  have hforcing (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      dist (A (u t) (b t)) (A (u t) (d t)) ≤ C * ε := by
    rw [dist_eq_norm, ← map_sub]
    exact (A (u t)).le_of_opNorm_le_of_le (hC _ (hustay t ⟨ht.1, ht.2.le⟩))
      (hb t ⟨ht.1, ht.2.le⟩)
  have he := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun t z => A z (d t)) (s := fun _ => closedBall z₀ R) hlip
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hforcing
    (fun t ht => hustay t ⟨ht.1, ht.2.le⟩)
    (fun t ht => (hv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun _ _ => le_of_eq (dist_self _)) (fun t ht => hvstay t ⟨ht.1, ht.2.le⟩)
    (show dist (u 0) (v 0) ≤ 0 by simp only [hinit, dist_self, le_refl])
  simpa only [add_zero, sub_zero, NNReal.coe_mul] using he

variable [CompleteSpace Q] {X : Type*}

/-- Uniformly Cauchy controls produce an actual uniform limit of normalized
trajectories in the fixed state ball. The continuity modulus of the solution
operator is derived from the actual ODE rather than supplied as an assumption. -/
theorem exists_uniform_limit_of_linear_control_odes
    (A : Q → E →L[ℝ] Q) (hA : Differentiable ℝ A)
    (z₀ : Q) (R : ℝ) (C D M : ℝ≥0)
    (hC : ∀ z ∈ closedBall z₀ R, ‖A z‖ ≤ C)
    (hD : ∀ z ∈ closedBall z₀ R, ‖fderiv ℝ A z‖ ≤ D)
    (γ : ℕ → ℝ × X → Q) (b : ℕ → ℝ × X → E) (U : Set X) (q₀ : Q)
    (hode : ∀ n, ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => γ n (s, x)) (A (γ n (t, x)) (b n (t, x))) t)
    (hstay : ∀ n, ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, γ n (t, x) ∈ closedBall z₀ R)
    (hzero : ∀ n, ∀ x ∈ U, γ n (0, x) = q₀)
    (hb : ∀ n, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ U, ‖b n q‖ ≤ M)
    (hbcauchy : UniformCauchySeqOn b atTop (Icc (0 : ℝ) 1 ×ˢ U)) :
    ∃ u : ℝ × X → Q,
      TendstoUniformlyOn γ u atTop (Icc (0 : ℝ) 1 ×ˢ U) ∧
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ U, u q ∈ closedBall z₀ R) ∧
      ∀ x ∈ U, u (0, x) = q₀ := by
  have hcauchy : UniformCauchySeqOn γ atTop
      (Icc (0 : ℝ) 1 ×ˢ U) := by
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
    have hest := dist_le_of_linear_control_odes A hA z₀ R C D M hC hD
      (hode m q.2 hq.2) (hode n q.2 hq.2) (hstay m q.2 hq.2) (hstay n q.2 hq.2)
      ((hzero m q.2 hq.2).trans (hzero n q.2 hq.2).symm)
      (fun t ht => hb n (t, q.2) ⟨ht, hq.2⟩)
      (fun t ht => by simpa only [dist_eq_norm] using
        (hN m hm n hn (t, q.2) ⟨ht, hq.2⟩).le) q.1 hq.1
    exact hest.trans_lt ((gronwallBound_mono le_rfl
      (mul_nonneg C.coe_nonneg hδ2.le) (mul_nonneg D.coe_nonneg M.coe_nonneg)
      hq.1.2).trans_lt hbound)
  let u : ℝ × X → Q := fun q => limUnder atTop (fun n => γ n q)
  have hpoint (q : ℝ × X) (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ U) :
      Tendsto (fun n => γ n q) atTop (𝓝 (u q)) :=
    (hcauchy.cauchySeq hq).tendsto_limUnder
  refine ⟨u, hcauchy.tendstoUniformlyOn_of_tendsto hpoint, ?_, ?_⟩
  · intro q hq
    exact isClosed_closedBall.mem_of_tendsto (hpoint q hq)
      (Eventually.of_forall fun n => hstay n q.2 hq.2 q.1 hq.1)
  · intro x hx
    apply tendsto_nhds_unique (hpoint (0, x) ⟨by simp, hx⟩)
    simpa only [hzero _ x hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => q₀) atTop (𝓝 q₀))

end ParametricODE
