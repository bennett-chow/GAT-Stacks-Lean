/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.CompatibleMixedJetField
import RicciFlow.Analysis.Calculus.EventualMixedJetLimits

/-! # A smooth closed-slab limit reconstructed from uniform actual mixed-jet limits -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus.Compactness
open DifferentialGeometry.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform limits of all actual mixed jets of an eventually smooth sequence
are the actual mixed derivatives of one jointly smooth field, on the original
closed time slab. The same field is the uniform zeroth-order limit. -/
theorem exists_smooth_limit_of_uniform_mixed_jet_limits
    {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    {f : ℕ → ℝ → E → F}
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (Function.uncurry (f n)) (Icc a b ×ˢ U))
    (g : ℕ → ∀ m : ℕ, ℝ × E → E [×m]→L[ℝ] F)
    (hconv : ∀ k m, TendstoUniformlyOn
      (fun n p => iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin k (fun s => f n s y) (Icc a b) p.1) p.2)
      (g k m) atTop (Icc a b ×ˢ U)) :
    ∃ u : ℝ → E → F,
      ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U) ∧
      TendstoUniformlyOn (fun n => Function.uncurry (f n))
        (Function.uncurry u) atTop (Icc a b ×ˢ U) ∧
      ∀ k m, TendstoUniformlyOn
        (fun n p => iteratedFDeriv ℝ m
          (fun y => iteratedDerivWithin k (fun s => f n s y) (Icc a b) p.1) p.2)
        (fun p => iteratedFDeriv ℝ m
          (fun y => iteratedDerivWithin k (fun s => u s y) (Icc a b) p.1) p.2)
        atTop (Icc a b ×ˢ U) := by
  have hcont (k m : ℕ) : ContinuousOn (g k m) (Icc a b ×ˢ U) := by
    apply (hconv k m).continuousOn
    apply Filter.Eventually.frequently
    filter_upwards [hf] with n hn
    exact (spatial_iteratedFDeriv_contDiffOn
      (G := fun t y => iteratedDerivWithin k (fun s => f n s y) (Icc a b) t) hU
      (time_iteratedDerivWithin_contDiffOn (uniqueDiffOn_Icc hab) hU hn k) m).continuousOn
  have htime (k m : ℕ) (p : ℝ × E) (hp : p ∈ Icc a b ×ˢ U) :
      HasDerivWithinAt (fun s => g k m (s, p.2)) (g (k + 1) m p) (Icc a b) p.1 :=
    hasDerivWithinAt_mixed_jet_limit_of_eventually hab hU Subset.rfl hf k m
      (hconv k m) (hconv (k + 1) m) hp.1 hp.2
  have hspace (k m : ℕ) (p : ℝ × E) (hp : p ∈ Icc a b ×ˢ U) :
      HasFDerivAt (fun y => g k m (p.1, y))
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
          (g k (m + 1) p)) p.2 :=
    hasFDerivAt_mixed_jet_limit_of_eventually (uniqueDiffOn_Icc hab)
      hU hU Subset.rfl hf k m (hconv k m) (hconv k (m + 1)) hp.1 hp.2
  obtain ⟨u, hu0, hu, hjet⟩ := exists_smooth_field_of_compatible_mixed_jets
    hab hU g hcont htime hspace
  refine ⟨u, hu, ?_, ?_⟩
  · let e := continuousMultilinearCurryFin0 ℝ E F
    have hc := e.isometry.uniformContinuous.comp_tendstoUniformlyOn (hconv 0 0)
    have hc' : TendstoUniformlyOn (fun n => Function.uncurry (f n))
        (fun p => e (g 0 0 p)) atTop (Icc a b ×ˢ U) := by
      simpa only [iteratedDerivWithin_zero, iteratedFDeriv_zero_eq_comp,
        Function.comp_def, Function.uncurry_def, e, LinearIsometryEquiv.apply_symm_apply] using hc
    exact hc'.congr_right (fun p _ => (hu0 p.1 p.2).symm)
  · intro k m
    exact (hconv k m).congr_right (fun p hp => (hjet k m p.1 hp.1 p.2 hp.2).symm)

end RicciFlow.Analysis.Calculus.Compactness
