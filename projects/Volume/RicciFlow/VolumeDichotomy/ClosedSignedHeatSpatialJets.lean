/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Restriction of joint smooth heat convergence to the first two spatial derivatives -/
noncomputable section
open Set Filter Topology DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Convergence on the spacetime chart gives the first spatial partial and
the iterated spatial partial on the same subsequence at the same physical time. -/
theorem closedLine_spatial_jets_of_smooth_spacetime_limit
    {J : Set ℝ} (hJ : IsOpen J) {V : Set E} (hV : IsOpen V)
    (F : ℕ → ℝ × E → ℝ) (u : ℝ × E → ℝ)
    (hF : ∀ n, ContDiffOn ℝ ∞ (F n) (J ×ˢ V)) (hu : ContDiffOn ℝ ∞ u (J ×ˢ V))
    (hc : MapCInfConvergenceOnCompacts (J ×ˢ V) F u)
    {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ V) (v w : E) :
    Tendsto (fun n => fderiv ℝ (fun y => F n (t,y)) x v) atTop
        (𝓝 (fderiv ℝ (fun y => u (t,y)) x v)) ∧
      Tendsto (fun n => fderiv ℝ (fun y => fderiv ℝ (fun z => F n (t,z)) y w) x v)
        atTop (𝓝 (fderiv ℝ (fun y => fderiv ℝ (fun z => u (t,z)) y w) x v)) := by
  let φ (y : E) := (t,y)
  have hφ : ContDiffOn ℝ ∞ φ V := contDiffOn_const.prodMk contDiffOn_id
  have hmap : MapsTo φ V (J ×ˢ V) := fun _ hy => ⟨ht, hy⟩
  have hconv := hc.precomp hV (hJ.prod hV) hφ hmap hF hu
  have hfn (n : ℕ) := (hF n).comp hφ hmap
  have hu' := hu.comp hφ hmap
  have hj (r : ℕ) (e : Fin r → E) : Tendsto
      (fun n => iteratedFDeriv ℝ r (F n ∘ φ) x e) atTop (𝓝 (iteratedFDeriv ℝ r (u ∘ φ) x e)) := by
    have hd := hconv.tendstoUniformlyOn_iteratedFDeriv hV (isCompact_singleton (x := x))
      (singleton_subset_iff.mpr hx) hfn hu' r
    exact (continuous_eval_const e).continuousAt.tendsto.comp (hd.tendsto_at (mem_singleton x))
  have second (f : E → ℝ) (hs : ContDiffOn ℝ ∞ f V) :
      iteratedFDeriv ℝ 2 f x ![v,w] = fderiv ℝ (fun y => fderiv ℝ f y w) x v := by
    have hdf := ((hs.contDiffAt (hV.mem_nhds hx)).fderiv_right (m := ∞) le_rfl).differentiableAt
      (by simp)
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply hdf (differentiableAt_const _)]
    simp [ContinuousLinearMap.flip_apply]
  refine ⟨?_, ?_⟩
  · simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, Function.comp_def, φ]
      using hj 1 ![v]
  · have hs := hj 2 ![v,w]
    simp_rw [second _ (hfn _), second _ hu'] at hs
    exact hs

end RicciFlow.VolumeDichotomy
