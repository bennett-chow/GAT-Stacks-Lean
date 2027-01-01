/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianTransport

/-!
# Joint domains for Gaussian profile and source integration

Compact translation support and an integrable source factor produce
actual product integrability of the Gaussian profile and its squared
drift. No properness or boundedness of the source-coordinate map is
required, and the source measure may have infinite mass.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace AnalyticMMP.TerminalMetric
open GaussianCalculus
variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [SFinite μ]
  {ρ : Measure ℝ} [IsFiniteMeasure ρ]
/-- Compact translation support produces joint integrability with any integrable source factor. -/
theorem integrable_gaussianPlaneProfile_mul_source_prod
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    {K : Set ℝ} (hK : IsCompact K) (hρ : ∀ᵐ s ∂ρ, s ∈ K)
    {Z : S → ℝ × ℝ} (hZ : Measurable Z) {f : S → ℝ} (hf : Integrable f μ) :
    Integrable (fun p : ℝ × S => gaussianPlaneProfile a b p.1 (Z p.2) * f p.2)
      (ρ.prod μ) := by
  obtain ⟨C, _, hC⟩ := exists_uniform_bound_gaussianPlaneProfile ha hb hca hcb hK
  have hm : Measurable (fun p : ℝ × S => gaussianPlaneProfile a b p.1 (Z p.2)) :=
    (contDiff_gaussianPlaneProfile ha hb).continuous.measurable.comp
      (measurable_fst.prodMk (hZ.comp measurable_snd))
  have hs : ∀ᵐ p : ℝ × S ∂ρ.prod μ, p.1 ∈ K :=
    Measure.quasiMeasurePreserving_fst.ae hρ
  refine (hf.comp_snd ρ).bdd_mul (c := C) hm.aestronglyMeasurable ?_
  filter_upwards [hs] with p hp
  simpa only [Real.norm_eq_abs] using hC p.1 hp (Z p.2)

/-- The actual squared Gaussian drift has the same joint integrability domain. -/
theorem integrable_gaussian_planeSecondSum_mul_source_prod
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    {K : Set ℝ} (hK : IsCompact K) (hρ : ∀ᵐ s ∂ρ, s ∈ K)
    {Z : S → ℝ × ℝ} (hZ : Measurable Z) {f : S → ℝ} (hf : Integrable f μ) :
    Integrable (fun p : ℝ × S => planeSecondSum (gaussianPlaneProfile a b p.1)
      (Z p.2) * f p.2) (ρ.prod μ) := by
  have ha' := (contDiff_infty_iff_deriv.mp ha).2
  have hb' := (contDiff_infty_iff_deriv.mp hb).2
  have h1 := integrable_gaussianPlaneProfile_mul_source_prod
    (contDiff_infty_iff_deriv.mp ha').2 hb hca.deriv.deriv hcb hK hρ hZ hf
  have h2 := integrable_gaussianPlaneProfile_mul_source_prod
    ha (contDiff_infty_iff_deriv.mp hb').2 hca hcb.deriv.deriv hK hρ hZ hf
  apply (h1.add h2).congr
  exact Filter.Eventually.of_forall fun p => by
    dsimp only
    rw [planeSecondSum, driftDerivative_x_twice_gaussianPlaneProfile ha,
      driftDerivative_y_twice_gaussianPlaneProfile hb, add_mul]
    simp only [Pi.add_apply, Prod.eta]

end AnalyticMMP.TerminalMetric
