/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Comap

/-! # Densities of mixtures of transition kernels in measurable coordinates -/

noncomputable section
open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace RicciFlow.Analysis.Integration.Measure
variable {X Y U V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace U] [MeasurableSpace V]

/-- Change both endpoint coordinates of a transition kernel and mix its
pointwise densities against an arbitrary finite terminal measure. -/
theorem comap_kernel_comp_eq_withDensity (e : U ≃ᵐ X) (h : V ≃ᵐ Y)
    (κ : Kernel Y X) (μ : Measure Y) [IsFiniteMeasure μ]
    (m : Measure U) [SFinite m] (k : V → U → ℝ≥0∞) (hk : Measurable (uncurry k))
    (hrow : ∀ z : Y, (κ z).map e.symm = m.withDensity (k (h.symm z))) :
    (κ ∘ₘ μ).comap e =
      m.withDensity (fun y => ∫⁻ z, k z y ∂(μ.map h.symm)) := by
  rw [← e.map_symm]
  ext A hA
  rw [Measure.map_apply e.symm.measurable hA,
    Measure.bind_apply (e.symm.measurable hA) κ.aemeasurable,
    withDensity_apply _ hA]
  let ν := μ.map h.symm
  have hi (z : Y) : κ z (e.symm ⁻¹' A) = ∫⁻ y in A, k (h.symm z) y ∂m := by
    rw [← Measure.map_apply e.symm.measurable hA,hrow,
      withDensity_apply _ hA]
  simp_rw [hi]
  rw [← lintegral_map (f := fun z => ∫⁻ y in A, k z y ∂m)
    hk.lintegral_prod_right h.symm.measurable]
  exact lintegral_lintegral_swap (μ := ν) (ν := m.restrict A) hk.aemeasurable

end RicciFlow.Analysis.Integration.Measure
