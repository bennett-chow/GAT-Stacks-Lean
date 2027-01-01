/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Differentiating translated Lipschitz weights

A signed integrable density on a bounded domain can be tested against translations
of a Lipschitz profile. Rademacher and translation invariance of Haar measure give
a Fréchet derivative at every center, justified by the actual Lipschitz domination.
-/
open MeasureTheory Filter Set
open scoped NNReal Topology
noncomputable section
namespace MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ] {Ω : Set E}

/-- The derivative of an integral with translated Lipschitz profile is the integral of the
negative profile derivative. The derivative integrand is itself Bochner integrable. -/
theorem hasFDerivAt_integral_mul_comp_sub_of_lipschitz {e : E → ℝ}
    (he : IntegrableOn e Ω μ) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {φ : E → ℝ} {C : ℝ≥0} (hφ : LipschitzWith C φ) (a : E) :
    IntegrableOn (fun y => -e y • fderiv ℝ φ (y - a)) Ω μ ∧
      HasFDerivAt (fun x => ∫ y in Ω, e y * φ (y - x) ∂μ)
        (∫ y in Ω, -e y • fderiv ℝ φ (y - a) ∂μ) a := by
  have hD : ∀ᵐ y ∂μ.restrict Ω, DifferentiableAt ℝ φ (y - a) := by
    apply ae_mono Measure.restrict_le_self
    simpa only [sub_eq_add_neg] using!
      (measurePreserving_add_right μ (-a)).quasiMeasurePreserving.ae hφ.ae_differentiableAt
  refine hasFDerivAt_integral_of_dominated_loc_of_lip' (s := Set.univ)
    (F := fun x y => e y * φ (y - x))
    (F' := fun y => -e y • fderiv ℝ φ (y - a))
    (bound := fun y => ‖e y‖ * (C : ℝ)) (by simp) ?_ ?_ ?_ ?_
    (he.norm.mul_const C) ?_
  · intro x _
    exact he.aestronglyMeasurable.mul
      ((hφ.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
  · exact he.mul_continuousOn_of_subset
      (hφ.continuous.comp (continuous_id.sub continuous_const)).continuousOn
      hΩ hΩb.isCompact_closure subset_closure
  · exact he.aestronglyMeasurable.neg.smul
      ((measurable_fderiv ℝ φ).comp (by fun_prop)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro y x _
    rw [← mul_sub, norm_mul]
    have hb := hφ.dist_le_mul (y - x) (y - a)
    rw [dist_sub_left, dist_eq_norm, dist_eq_norm] at hb
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (norm_nonneg (e y))
  · filter_upwards [hD] with y hy
    have hsub : HasFDerivAt (fun x : E => y - x) (-ContinuousLinearMap.id ℝ E) a := by
      simpa only [zero_sub, Pi.sub_apply, id_eq] using!
        (hasFDerivAt_const y a).sub (hasFDerivAt_id a)
    convert! (hy.hasFDerivAt.comp a hsub).const_mul (e y) using 1
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.id_apply, map_neg, smul_eq_mul]
    ring

end MeasureTheory
