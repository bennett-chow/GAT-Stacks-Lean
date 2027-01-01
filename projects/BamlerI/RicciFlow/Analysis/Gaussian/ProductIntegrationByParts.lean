/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.RealIntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi

/-! # Gaussian integration by parts with additional variables -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace RicciFlow.Analysis.Gaussian

/-- Integration by parts in the real Gaussian coordinate of a product.
The derivative hypothesis describes the actual one-variable derivative. -/
theorem integral_deriv_gaussianReal_prod {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {f f' : ℝ × X → ℝ}
    (hd : ∀ y x, HasDerivAt (fun t => f (t, y)) (f' (x, y)) x)
    (hf : Integrable f ((gaussianReal 0 1).prod μ))
    (hf' : Integrable f' ((gaussianReal 0 1).prod μ))
    (hxf : Integrable (fun z => z.1 * f z) ((gaussianReal 0 1).prod μ)) :
    ∫ z, f' z ∂(gaussianReal 0 1).prod μ =
      ∫ z, z.1 * f z ∂(gaussianReal 0 1).prod μ := by
  rw [integral_prod_symm _ hf', integral_prod_symm _ hxf]
  apply integral_congr_ae
  filter_upwards [hf.prod_left_ae, hf'.prod_left_ae, hxf.prod_left_ae] with y hy hy' hxy
  have he : deriv (fun t => f (t, y)) = fun t => f' (t, y) :=
    funext fun x => (hd y x).deriv
  have h := integral_deriv_gaussianReal_zero_one
    (fun x => (hd y x).differentiableAt) hy (he ▸ hy') hxy
  simpa only [he] using h

/-- Gaussian integration by parts in any coordinate of a finite product.
The actual coordinate insertion fixes every other coordinate. -/
theorem integral_deriv_pi_gaussian {n : ℕ} (i : Fin (n + 1))
    {f f' : (Fin (n + 1) → ℝ) → ℝ}
    (hd : ∀ y x, HasDerivAt (fun t => f (i.insertNth t y))
      (f' (i.insertNth x y)) x)
    (hf : Integrable f (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1))
    (hf' : Integrable f' (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1))
    (hxf : Integrable (fun z => z i * f z)
      (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1)) :
    ∫ z, f' z ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1) =
      ∫ z, z i * f z ∂Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 1) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hm := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => gaussianReal 0 1) i).symm
  have he (z : ℝ × (Fin n → ℝ)) : e z = i.insertNth z.1 z.2 := rfl
  have hi (z : ℝ × (Fin n → ℝ)) : (e z) i = z.1 := by
    simp only [he, Fin.insertNth_apply_same]
  rw [← hm.integral_comp' f', ← hm.integral_comp' (fun z => z i * f z)]
  change (∫ z, f' (e z) ∂(gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) =
    ∫ z, (e z) i * f (e z) ∂(gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)
  simp_rw [hi]
  apply integral_deriv_gaussianReal_prod
  · intro y x
    simpa only [he] using hd y x
  · exact (hm.integrable_comp_emb e.measurableEmbedding).mpr hf
  · exact (hm.integrable_comp_emb e.measurableEmbedding).mpr hf'
  · have h := (hm.integrable_comp_emb e.measurableEmbedding).mpr hxf
    change Integrable (fun z => (e z) i * f (e z)) _ at h
    simpa only [hi] using h

end RicciFlow.Analysis.Gaussian
