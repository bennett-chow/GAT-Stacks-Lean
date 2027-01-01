/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Smoothness.Closure
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Smooth limits retaining every face of a closed convex observation set -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus.Compactness
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform convergence of all actual full jets on a convex regular closed set
produces one smooth limit with those exact within-jets, including all corners.
The sequence may become smooth only after a finite prefix. -/
theorem exists_smooth_limit_of_uniform_full_jet_limits
    {S Q : Set E} (hS : UniqueDiffOn ℝ S) (hQ : Convex ℝ Q)
    (hQD : UniqueDiffOn ℝ Q) (hQS : Q ⊆ S) (hreg : closure (interior Q) = Q)
    {f : ℕ → E → F} (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) S)
    (g : ∀ k : ℕ, E → E [×k]→L[ℝ] F)
    (hconv : ∀ k, TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ k (f n) S) (g k) atTop Q) :
    ∃ u : E → F, ContDiffOn ℝ ∞ u Q ∧
      TendstoUniformlyOn f u atTop Q ∧
      ∀ k, EqOn (g k) (iteratedFDerivWithin ℝ k u Q) Q := by
  let e := continuousMultilinearCurryFin0 ℝ E F
  let u (x : E) := e (g 0 x)
  have hg (k : ℕ) : ContinuousOn (g k) Q := by
    apply (hconv k).continuousOn
    apply Filter.Eventually.frequently
    filter_upwards [hf] with n hn
    exact ((hn.continuousOn_iteratedFDerivWithin (by simp) hS).mono hQS)
  have hu : ContinuousOn u Q := e.continuous.comp_continuousOn (hg 0)
  have hderiv (k : ℕ) (x : E) (hx : x ∈ interior Q) :
      HasFDerivAt (g k) (g (k + 1) x).curryLeft x := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hf
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F
    have hc := L.isometry.uniformContinuous.comp_tendstoUniformlyOn
      ((hconv (k + 1)).seq_tendstoUniformlyOn (fun n => n + N) (tendsto_add_atTop_nat N))
    apply hasFDerivAt_of_tendstoUniformlyOn isOpen_interior (hc.mono interior_subset)
    · intro n y hy
      exact (((hN (n + N) (Nat.le_add_left _ _)).ftaylorSeriesWithin hS).fderivWithin
        k (by exact_mod_cast (show (k : ℕ∞) < ⊤ by simp)) y (hQS (interior_subset hy))).hasFDerivAt
        (Filter.mem_of_superset (isOpen_interior.mem_nhds hy) (interior_subset.trans hQS))
    · intro y hy
      exact ((hconv k).seq_tendstoUniformlyOn (fun n => n + N)
        (tendsto_add_atTop_nat N)).tendsto_at (interior_subset hy)
    · exact hx
  have ht : HasFTaylorSeriesUpToOn ∞ u (fun x k => g k x) (interior Q) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rfl
    · intro k hk x hx
      exact (hderiv k x hx).hasFDerivWithinAt
    · intro k hk
      exact (hg k).mono interior_subset
  have htc : HasFTaylorSeriesUpToOn ∞ u (fun x k => g k x) Q := by
    rw [← hreg]
    exact ht.closure_of_continuousOn hQ.interior isOpen_interior
      (by simpa only [hreg] using hu) (fun k _ => by simpa only [hreg] using hg k)
  refine ⟨u, htc.contDiffOn, ?_, ?_⟩
  · have hc := e.isometry.uniformContinuous.comp_tendstoUniformlyOn (hconv 0)
    simpa only [iteratedFDerivWithin_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply, u, e] using hc
  · intro k x hx
    exact htc.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) hQD hx

end RicciFlow.Analysis.Calculus.Compactness
