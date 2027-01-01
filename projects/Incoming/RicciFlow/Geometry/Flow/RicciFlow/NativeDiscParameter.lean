/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFrame

/-! # Differentiating compact parameter integrals -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Differentiate in the parameter near one contact, allowing
all bounds to depend on the parameter neighborhood. -/
def nativeDiscParameterContract : Prop :=
  ∀ (U : Set ℝ) (a b : ℝ) (F D : ℝ → ℝ → ℝ), IsOpen U → a ≤ b →
    ContinuousOn (Function.uncurry F) (U ×ˢ Icc a b) →
    ContinuousOn (Function.uncurry D) (U ×ˢ Icc a b) →
    (∀ x ∈ U, ∀ y ∈ Icc a b, HasDerivAt (fun s => F s y) (D x y) x) →
    ∀ x ∈ U, HasDerivAt (fun s => ∫ y in a..b, F s y) (∫ y in a..b, D x y) x

private theorem slice_int (U : Set ℝ) (a b : ℝ) (F : ℝ → ℝ → ℝ)
    (hc : ContinuousOn (Function.uncurry F) (U ×ˢ Icc a b)) (x : ℝ) (hx : x ∈ U) :
    IntegrableOn (F x) (Ioc a b) volume := by
  have h : ContinuousOn (F x) (Icc a b) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx, hy⟩)
  exact (h.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- Restrict the parameter to a compact neighborhood of the
current point. The derivative bound is needed only there. -/
theorem native_disc_parameter : nativeDiscParameterContract := by
  intro U a b F D ho hab hc hd h x hx
  obtain ⟨K, hk, hi, hu⟩ := exists_compact_subset ho hx
  obtain ⟨C, hC⟩ := (hk.prod (isCompact_Icc (a := a) (b := b))).bddAbove_image
    (hd.norm.mono (prod_mono_left hu))
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc a b)) (F := F) (F' := D) (bound := fun _ => C)
    (mem_interior_iff_mem_nhds.mp hi)
    ((show ∀ᶠ y in 𝓝 x, y ∈ U from ho.mem_nhds hx).mono
       fun y hy => (slice_int U a b F hc y hy).aestronglyMeasurable)
    (slice_int U a b F hc x hx) (slice_int U a b D hd x hx).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy t ht
      exact hC (mem_image_of_mem _ (show (t, y) ∈ K ×ˢ Icc a b from
        ⟨ht, Ioc_subset_Icc_self hy⟩)))
    (integrableOn_const measure_Ioc_lt_top.ne)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy t ht
      exact h t (hu ht) y (Ioc_subset_Icc_self hy))
  simp only [intervalIntegral.integral_of_le hab]
  exact he.2

end DifferentialGeometry.PDE.RicciFlow
end
