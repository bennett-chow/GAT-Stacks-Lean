/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Algebra.Order.Field

/-! # Quantitative initial continuity survives forward heat limits -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy
variable {M : Type*} [TopologicalSpace M]

/-- Pointwise convergence preserves the uniform closed-flow initial estimate. -/
theorem closedForward_initial_estimate_of_tendsto
    {u : ℕ → ℝ} {v φ D a t : ℝ}
    (hu : Tendsto u atTop (𝓝 v))
    (hbound : ∀ᶠ j in atTop, |u j - φ| ≤ D * (t - a)) :
    |v - φ| ≤ D * (t - a) := by
  exact le_of_tendsto ((hu.sub_const φ).abs) hbound

/-- A spatially uniform linear initial estimate proves joint continuity at
all initial points. In particular no uniform Hessian bound for the limiting
solution, or time regularity at its initial edge, is an input. -/
theorem closedForward_continuousWithinAt_initial
    {a b D : ℝ} {U : ℝ → M → ℝ} {φ : M → ℝ}
    (hφ : Continuous φ) (hinit : U a = φ)
    (hbound : ∀ t ∈ Icc a b, ∀ x, |U t x - φ x| ≤ D * (t - a)) (x : M) :
    ContinuousWithinAt (Function.uncurry U) (Icc a b ×ˢ univ) (a, x) := by
  let S : Set (ℝ × M) := Icc a b ×ˢ univ
  have hb : ∀ᶠ z : ℝ × M in 𝓝[S] (a, x),
      ‖U z.1 z.2 - φ z.2‖ ≤ D * (z.1 - a) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (Real.norm_eq_abs _).trans_le (hbound z.1 hz.1 z.2)
  have hzero : Tendsto (fun z : ℝ × M => U z.1 z.2 - φ z.2)
      (𝓝[S] (a, x)) (𝓝 0) := by
    apply squeeze_zero_norm' hb
    have hc : Tendsto (fun z : ℝ × M => D*(z.1-a)) (𝓝 (a,x)) (𝓝 (D*(a-a))) :=
      (continuous_const.mul (continuous_fst.sub continuous_const)).continuousAt
    simpa only [sub_self,mul_zero] using hc.mono_left nhdsWithin_le_nhds
  have hφlim := (hφ.comp continuous_snd).continuousAt.tendsto.mono_left
    (show 𝓝[S] (a, x) ≤ 𝓝 (a, x) from nhdsWithin_le_nhds)
  have hh := hzero.add hφlim
  change Tendsto (fun z : ℝ × M => U z.1 z.2) (𝓝[S] (a,x)) (𝓝 (U a x))
  rw [hinit]
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hh

end RicciFlow.VolumeDichotomy
