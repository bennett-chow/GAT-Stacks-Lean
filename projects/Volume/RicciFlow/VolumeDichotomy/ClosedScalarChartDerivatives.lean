/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # First and second scalar derivatives on a physical slice -/
noncomputable section
open Set Filter DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The signed first and second directional derivatives converge at a chart
point even when the early source rows lie outside the chart time. -/
theorem closedScalar_slice_derivatives_of_smooth_convergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set E} (hV : IsOpen V)
    {f : ℕ → E → ℝ} {g : E → ℝ} (h : MapCInfConvergenceOnCompacts V f g)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) V) (hg : ContDiffOn ℝ ∞ g V)
    {x : E} (hx : x ∈ V) (v w : E) :
    Tendsto (fun i => fderiv ℝ (f i) x v) atTop (𝓝 (fderiv ℝ g x v)) ∧
      Tendsto (fun i => fderiv ℝ (fun y => fderiv ℝ (f i) y w) x v) atTop
        (𝓝 (fderiv ℝ (fun y => fderiv ℝ g y w) x v)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  have hs : StrictMono (fun i : ℕ => i + N) := fun _ _ hi => Nat.add_lt_add_right hi N
  have jet (k : ℕ) (e : Fin k → E) :
      Tendsto (fun i => iteratedFDeriv ℝ k (f (i + N)) x e) atTop
        (𝓝 (iteratedFDeriv ℝ k g x e)) := by
    have H := (h.comp_subseq hs).tendstoUniformlyOn_iteratedFDeriv hV (isCompact_singleton (x := x))
      (singleton_subset_iff.mpr hx) (fun i => hN (i + N) (Nat.le_add_left N i)) hg k
    exact (continuous_eval_const e).continuousAt.tendsto.comp (H.tendsto_at (mem_singleton x))
  constructor <;> apply (tendsto_add_atTop_iff_nat N).mp
  · simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] using jet 1 ![v]
  · have second (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u V) :
        iteratedFDeriv ℝ 2 u x ![v,w] = fderiv ℝ (fun y => fderiv ℝ u y w) x v := by
      have hd := ((hu.contDiffAt (hV.mem_nhds hx)).fderiv_right (m := ∞) le_rfl).differentiableAt
        (by simp)
      rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
      simp [ContinuousLinearMap.flip_apply]
    have H := jet 2 ![v,w]
    simp_rw [second _ (hN (_ + N) (Nat.le_add_left N _)), second _ hg] at H
    exact H

end RicciFlow.VolumeDichotomy
