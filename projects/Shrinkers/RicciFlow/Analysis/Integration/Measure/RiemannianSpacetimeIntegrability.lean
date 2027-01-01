/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeCompactTests
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Spacetime integrability from bounded actual slice masses -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.Integral.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Nonnegative continuous densities with finite, uniformly bounded actual
slice integrals are integrable against the canonical evolving spacetime
volume. Spatial compactness and finite total volume are not required. -/
theorem integrable_riemannianSpacetimeMeasure_of_bounded_nonneg_slice_integrals
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    {a b : ℝ} (hKU : Icc a b ⊆ U)
    {F : ℝ × M → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ univ))
    (hF0 : ∀ t ∈ Icc a b, ∀ x, 0 ≤ F (t, x))
    (hFi : ∀ t ∈ Icc a b, Integrable (fun x => F (t, x)) (riemannianVolumeMeasure I M (g t)))
    {C : ℝ} (hFC : ∀ t ∈ Icc a b,
      (∫ x, F (t, x) ∂riemannianVolumeMeasure I M (g t)) ≤ C) :
    Integrable F (riemannianSpacetimeMeasure q g a b) := by
  classical
  let G := (Icc a b ×ˢ (univ : Set M)).piecewise F (fun _ => (0 : ℝ))
  have hGm : Measurable G := hF.measurable_piecewise continuousOn_const
    (measurableSet_Icc.prod MeasurableSet.univ)
  have hGF (t : ℝ) (ht : t ∈ Icc a b) (x : M) : G (t, x) = F (t, x) :=
    piecewise_eq_of_mem _ _ _ ⟨ht, mem_univ x⟩
  have hG0 (p : ℝ × M) : 0 ≤ G p := by
    by_cases hp : p ∈ Icc a b ×ˢ (univ : Set M)
    · rw [show G p = F p from piecewise_eq_of_mem _ _ _ hp]
      exact hF0 p.1 hp.1 p.2
    · rw [show G p = 0 from piecewise_eq_of_notMem _ _ _ hp]
  have hGi : Integrable G (riemannianSpacetimeMeasure q g a b) := by
    refine ⟨hGm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hG0)).mpr ?_⟩
    rw [lintegral_riemannianSpacetimeMeasure q g hU hg hKU _ hGm.ennreal_ofReal]
    calc
      _ ≤ ∫⁻ _t in Icc a b, ENNReal.ofReal C := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simp_rw [hGF t ht]
        rw [← ofReal_integral_eq_lintegral_ofReal (hFi t ht)
          (Eventually.of_forall (hF0 t ht))]
        exact ENNReal.ofReal_le_ofReal (hFC t ht)
      _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  apply hGi.congr
  filter_upwards [ae_mem_riemannianSpacetimeMeasure q g a b] with p hp
  exact hGF p.1 hp p.2
/-- Spacetime integrability gives integrable actual slices almost everywhere
and an integrable function of their actual moving-volume integrals. -/
theorem integrable_riemannianSpacetimeMeasure_slices
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    {a b : ℝ} (hKU : Icc a b ⊆ U)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × M → F} (hf : Integrable f (riemannianSpacetimeMeasure q g a b)) :
    (∀ᵐ t ∂volume.restrict (Icc a b),
      Integrable (fun x => f (t, x)) (riemannianVolumeMeasure I M (g t))) ∧
    IntegrableOn (fun t => ∫ x, f (t, x) ∂riemannianVolumeMeasure I M (g t)) (Icc a b) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) q
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite q
  let ρ := riemannianSpacetimeDensity q g a b
  have hρ := (measurable_riemannianSpacetimeDensity q g hU hg hKU).coe_nnreal_ennreal
  have hp : Integrable (fun p => (ρ p : ℝ) • f p) ((volume.restrict (Icc a b)).prod μ) := by
    simpa only [riemannianSpacetimeMeasure, spacetimeMeasure, ENNReal.coe_toReal] using
      (integrable_withDensity_iff_integrable_smul' hρ
        (Eventually.of_forall (fun _ => ENNReal.coe_lt_top))).mp hf
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hp.prod_right_ae] with t ht hi
    rw [riemannianVolumeMeasure_eq_spacetimeDensity q g ht]
    have hρt : Measurable (fun x => (ρ (t, x) : ℝ≥0∞)) :=
      hρ.comp (measurable_const.prodMk measurable_id)
    apply (integrable_withDensity_iff_integrable_smul' hρt
      (Eventually.of_forall (fun _ => ENNReal.coe_lt_top))).mpr
    simpa only [ENNReal.coe_toReal] using hi
  · apply hp.integral_prod_left.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g t)]
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg (fun v : ℝ => v • f (t, x)) (riemannianSpacetimeDensity_eq q g ht x)
end DifferentialGeometry.Integral.Measure
