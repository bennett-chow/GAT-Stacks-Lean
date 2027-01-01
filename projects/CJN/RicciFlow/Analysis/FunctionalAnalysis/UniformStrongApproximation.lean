/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Interchanging uniform operator approximation and strong limits

If operator approximations converge strongly for each approximation index and
their norm error is uniform in the sequence index, their strong limits converge
in operator norm. The original operators converge strongly to that same limit.
-/

open Filter
open scoped Topology
namespace ContinuousLinearMap
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Uniform operator norm approximation passes strong limits and yields an operator norm limit. -/
theorem exists_limit_of_uniform_strong_approximation
    (A : ℕ → E →L[𝕜] F) (B : ℕ → ℕ → E →L[𝕜] F) (T : ℕ → E →L[𝕜] F)
    (hBT : ∀ j x, Tendsto (fun n => B j n x) atTop (𝓝 (T j x)))
    (hAB : ∀ ε > 0, ∀ᶠ j in atTop, ∀ n, ‖A n - B j n‖ ≤ ε) :
    ∃ S : E →L[𝕜] F, Tendsto T atTop (𝓝 S) ∧
      ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (S x)) := by
  have hc : CauchySeq T := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hAB (ε / 3) (by positivity))
    refine ⟨J, fun j hj k hk => ?_⟩
    have hnorm : ‖T j - T k‖ ≤ 2 * (ε / 3) := by
      apply opNorm_le_bound _ (by positivity)
      intro x
      change ‖T j x - T k x‖ ≤ _
      apply le_of_tendsto ((hBT j x).sub (hBT k x)).norm
      apply Eventually.of_forall
      intro n
      have hdist : ‖B j n - B k n‖ ≤ 2 * (ε / 3) := by
        calc
          ‖B j n - B k n‖ ≤ ‖B j n - A n‖ + ‖A n - B k n‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ε / 3 + ε / 3 := add_le_add (by simpa only [norm_sub_rev] using hJ j hj n)
            (hJ k hk n)
          _ = 2 * (ε / 3) := by ring
      exact (B j n - B k n).le_of_opNorm_le hdist x
    rw [dist_eq_norm]
    linarith
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨S, hS, fun x => ?_⟩
  have hu : TendstoUniformly (fun j n => B j n x) (fun n => A n x) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    let δ := ε / (‖x‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [hAB δ hδ] with j hj
    intro n
    rw [dist_eq_norm]
    have he : ‖A n x - B j n x‖ ≤ δ * ‖x‖ := (A n - B j n).le_of_opNorm_le (hj n) x
    have hsmall : δ * ‖x‖ < ε := by
      have hh : δ * (‖x‖ + 1) = ε := by dsimp only [δ]; field_simp
      nlinarith
    exact he.trans_lt hsmall
  exact hu.tendsto_of_eventually_tendsto (Eventually.of_forall fun j => hBT j x)
    (((ContinuousLinearMap.apply 𝕜 F x).continuous.tendsto S).comp hS)
end ContinuousLinearMap
