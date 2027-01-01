/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelBufferMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! # Moment-dominated cutoff errors and one inner selection

The measure can be the joint kernel-time measure on a compact pre-pole slab.
The cutoff errors vanish below the potential threshold and are dominated by
an integrable moment weight. The inner approximation is chosen only after
all cutoff and finite-derivative requirements have been fixed.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- A potential-shell error dominated by an integrable weight has vanishing
integral as the cutoff threshold increases. This retains the actual errors
and moment measure; no small-error conclusion is supplied as a hypothesis. -/
theorem potential_shell_error_integral_tendsto_zero
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : X → ℝ)
    (W : X → ℝ) (hW : Integrable W μ) (error : ℕ → X → ℝ)
    (hmeas : ∀ n, AEStronglyMeasurable (error n) μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖error n x‖ ≤ |W x|)
    (hzero : ∀ (n : ℕ) x, F x < (n : ℝ) → error n x = 0) :
    Tendsto (fun n => ∫ x, error n x ∂μ) atTop (𝓝 0) := by
  have hpoint (x : X) : Tendsto (fun n => error n x) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (F x)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hzero n x (hN.trans_le (by exact_mod_cast hn))).symm
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun x => |W x|) hmeas hW.abs hbound (Eventually.of_forall hpoint)

/-- Heat residual and gradient-increment errors may be truncated with one
cutoff. The finite collection also allows other kernel-moment errors. -/
theorem exists_common_potential_cutoff
    {X ι : Type*} [MeasurableSpace X] [Finite ι]
    (μ : Measure X) (F : X → ℝ) (W : ι → X → ℝ)
    (hW : ∀ i, Integrable (W i) μ) (error : ι → ℕ → X → ℝ)
    (hmeas : ∀ i n, AEStronglyMeasurable (error i n) μ)
    (hbound : ∀ i n, ∀ᵐ x ∂μ, ‖error i n x‖ ≤ |W i x|)
    (hzero : ∀ i (n : ℕ) x, F x < (n : ℝ) → error i n x = 0)
    {ε : ℝ} (hε : 0 < ε) (L₀ : ℕ) :
    ∃ L : ℕ, L₀ ≤ L ∧ ∀ i, |∫ x, error i L x ∂μ| < ε := by
  have he (i) : ∀ᶠ n in atTop, |∫ x, error i n x ∂μ| < ε := by
    have h := potential_shell_error_integral_tendsto_zero μ F (W i) (hW i)
      (error i) (hmeas i) (hbound i) (hzero i)
    simpa only [Real.dist_eq, sub_zero] using h.eventually (Metric.ball_mem_nhds 0 hε)
  have hall : ∀ᶠ n in atTop, ∀ i, |∫ x, error i n x ∂μ| < ε :=
    eventually_all.mpr he
  exact ((eventually_ge_atTop L₀).and hall).exists

/-- Each outer model has its own inner approximation sequence. Once a finite
list of compact-domain, moment, cutoff and derivative requirements is fixed,
one inner index meets every requirement and any prescribed scale lower bound.
This does not extract or assume a metric-flow limit. -/
theorem exists_single_inner_diagonal
    (P : ℕ → ℕ → ℕ → Prop) (hP : ∀ i k, ∀ᶠ n in atTop, P i k n)
    (lower : ℕ → ℕ) :
    ∃ inner : ℕ → ℕ, (∀ i, lower i ≤ inner i) ∧ ∀ i k, k ≤ i → P i k (inner i) := by
  classical
  have hall (i : ℕ) : ∀ᶠ n in atTop, ∀ k : Fin (i+1), P i k n :=
    eventually_all.mpr (fun k => hP i k)
  have hex (i : ℕ) : ∃ n, lower i ≤ n ∧ ∀ k ≤ i, P i k n := by
    obtain ⟨n, hn, hp⟩ := ((eventually_ge_atTop (lower i)).and (hall i)).exists
    exact ⟨n, hn, fun k hk => hp ⟨k, by omega⟩⟩
  choose inner hinner using hex
  exact ⟨inner, fun i => (hinner i).1, fun i => (hinner i).2⟩

end RicciFlow.VolumeDichotomy
