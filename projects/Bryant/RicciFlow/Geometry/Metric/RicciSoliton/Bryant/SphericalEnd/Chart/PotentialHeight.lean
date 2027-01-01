/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-! # Potential height along a transported level set

An integral curve of a smooth field differentiating the potential to one on a
superlevel set remains there for the entire range predicted by its initial
height. The argument includes negative times, which give the inverse chart.
-/

noncomputable section
open Set Filter Manifold
open scoped Manifold Topology
open DifferentialGeometry.Analysis.Calculus
namespace BryantBlueprint

/-- A continuous height increasing at unit speed on its open superlevel set
agrees with the affine trajectory for as long as the predicted height is above
the threshold. -/
theorem height_eq_add_of_unit_derivative {u : ℝ → ℝ} {a : ℝ} (hu : Continuous u)
    (hd : ∀ s, a < u s → HasDerivAt u 1 s) (h₀ : a < u 0) (t : ℝ)
    (ht : a < u 0 + t) : u t = u 0 + t := by
  let v (s : ℝ) := u 0 + s
  let A := {s | u s = v s}
  have hA : IsClosed A := isClosed_eq hu (continuous_const.add continuous_id)
  have hv (s : ℝ) : HasDerivAt v 1 s := (hasDerivAt_id s).const_add (u 0)
  have hlocal {s : ℝ} (hs : a < v s) (heq : s ∈ A) : s ∈ interior A := by
    change u s = v s at heq
    have hn := (hu.continuousAt (x := s)).eventually (lt_mem_nhds (heq.symm ▸ hs))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (Metric.ball_mem_nhds s hr)
    have hd' (y : ℝ) (hy : y ∈ Metric.ball s r) := hd y (hball hy)
    exact Metric.isOpen_ball.eqOn_of_deriv_eq Metric.isPreconnected_ball
      (fun y hy => (hd' y hy).differentiableAt.differentiableWithinAt)
      (fun y _ => (hv y).differentiableAt.differentiableWithinAt)
      (fun y hy => (hd' y hy).deriv.trans (hv y).deriv.symm)
      (Metric.mem_ball_self hr) heq
  have hz : (0 : ℝ) ∈ A := by simp [A, v]
  have hm : Ioi (a - u 0) ⊆ interior A := by
    apply isPreconnected_Ioi.subset_of_closure_inter_subset isOpen_interior
    · refine ⟨0, by change a - u 0 < 0; linarith, hlocal ?_ hz⟩
      simpa [v] using h₀
    · rintro s ⟨hs, hs'⟩
      have hsa : s ∈ A := closure_minimal interior_subset hA hs
      apply hlocal _ hsa
      change a - u 0 < s at hs'
      dsimp [v]
      linarith
  change t ∈ A
  exact interior_subset (hm (show t ∈ Ioi (a - u 0) by change a - u 0 < t; linarith))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Potential height along an integral curve on the whole time interval for which
the affine height stays above the threshold. -/
theorem integralCurve_height_eq_add {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ) f)
    {X : (x : M) → TangentSpace I x} {a : ℝ}
    (hX : ∀ x, a < f x → mfderiv I 𝓘(ℝ) f x (X x) = (1 : ℝ))
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) (h₀ : a < f (γ 0)) {t : ℝ}
    (ht : a < f (γ 0) + t) : f (γ t) = f (γ 0) + t := by
  apply height_eq_add_of_unit_derivative (hf.continuous.comp hγ.continuous) _ h₀ t ht
  intro s hs
  apply (hasDerivAt_comp_mfderiv_along I f γ s (hf (γ s)) (hγ s).mdifferentiableAt).congr_deriv
  have hvel : mfderiv 𝓘(ℝ) I γ s (realTangentOne s) = X (γ s) := by
    rw [(hγ s).mfderiv]
    exact one_smul ℝ (X (γ s))
  rw [hvel]
  exact hX _ hs

end BryantBlueprint
