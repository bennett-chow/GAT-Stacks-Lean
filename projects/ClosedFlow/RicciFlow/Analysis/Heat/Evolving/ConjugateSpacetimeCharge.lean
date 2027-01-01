/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeIntegral
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # One ordinary spacetime charge for the supplied conjugate kernel

The measure uses the original changing Riemannian volumes and the actual
kernel density. Its zero extension is only for Borel measurability. Tonelli
identifies its total mass with the original moving-kernel expectation.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same actual ordinary spacetime measure is used for every stopping
window in the fixed integration band. Spatial-time ordering matches P-star. -/
def conjugateSpacetimeChargeMeasure (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (T : ℝ) (p : M) (a b : ℝ) (F : ℝ → M → ℝ) :
    Measure (M × ℝ) :=
  Measure.map Prod.swap ((riemannianSpacetimeMeasure (g a) g a b).withDensity
    (fun z => ENNReal.ofReal ((Icc a b ×ˢ univ).indicator
      (fun z : ℝ × M => F z.1 z.2 * K p T z.2 z.1) z)))

omit [I.Boundaryless] in
/-- Continuity on the actual compact positive-gap band supplies global
Borel measurability of the zero-extended density. -/
theorem IsEvolvingHeatKernel.measurable_conjugateSpacetimeChargeDensity
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {c T a b : ℝ}
    (hK : IsEvolvingHeatKernel g c T K) (hca : c ≤ a) (hbT : b < T)
    (p : M) (F : ℝ → M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ)) :
    Measurable (fun z => ENNReal.ofReal ((Icc a b ×ˢ univ).indicator
      (fun z : ℝ × M => F z.1 z.2 * K p T z.2 z.1) z)) := by
  classical
  have hsub : Icc a b ⊆ Ico c T := fun t ht =>
    ⟨hca.trans ht.1, ht.2.trans_lt hbT⟩
  have hc := hF.mul ((hK.smooth.contMDiff_earlier le_rfl p).continuousOn.mono
    (prod_mono hsub Subset.rfl))
  have hm := hc.measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
    (measurableSet_Icc.prod MeasurableSet.univ)
  have heq : (Icc a b ×ˢ (univ : Set M)).piecewise
      (fun z : ℝ × M => F z.1 z.2 * K p T z.2 z.1) (fun _ => 0) =
      (Icc a b ×ˢ univ).indicator
        (fun z : ℝ × M => F z.1 z.2 * K p T z.2 z.1) := by
    funext z
    by_cases hz : z ∈ Icc a b ×ˢ (univ : Set M)
    · rw [Set.piecewise_eq_of_mem _ _ _ hz, Set.indicator_of_mem hz]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz, Set.indicator_of_notMem hz]
  change Measurable ((Icc a b ×ˢ (univ : Set M)).piecewise
    (fun z : ℝ × M => F z.1 z.2 * K p T z.2 z.1) (fun _ => 0)) at hm
  rw [heq] at hm
  exact hm.ennreal_ofReal

omit [I.Boundaryless] in
/-- Tonelli gives the exact ordinary total mass, not a merely assumed
charge estimate. Compactness and actual kernel continuity derive every
integrability assertion used in the identity. -/
theorem IsEvolvingHeatKernel.conjugateSpacetimeChargeMeasure_univ
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {c T a b : ℝ}
    (hK : IsEvolvingHeatKernel g c T K) (hg : MetricFamilyLocallySmoothOn g c T)
    (hca : c < a) (hab : a ≤ b) (hbT : b < T) (p : M)
    (F : ℝ → M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hF0 : ∀ t ∈ Icc a b, ∀ x, 0 ≤ F t x) :
    conjugateSpacetimeChargeMeasure g K T p a b F univ =
      ENNReal.ofReal (∫ t in a..b, ∫ x, F t x ∂conjugateKernelMeasure g K T p t) := by
  classical
  let f : ℝ × M → ℝ := (Icc a b ×ˢ univ).indicator
    (fun z : ℝ × M => F z.1 z.2 * K p T z.2 z.1)
  have hm := hK.measurable_conjugateSpacetimeChargeDensity hca.le hbT p F hF
  have hsub : Icc a b ⊆ Ioo c T := fun t ht =>
    ⟨hca.trans_le ht.1, ht.2.trans_lt hbT⟩
  have hsub' : Icc a b ⊆ Icc c T := hsub.trans Ioo_subset_Icc_self
  have hmetric := hg.contMDiffOn.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  rw [conjugateSpacetimeChargeMeasure, Measure.map_apply measurable_swap MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [lintegral_riemannianSpacetimeMeasure (g a) g isOpen_Ioo hmetric hsub _ hm]
  have hslice (t : ℝ) (ht : t ∈ Icc a b) :
      (∫⁻ x, ENNReal.ofReal (f (t, x)) ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) =
        ENNReal.ofReal (∫ x, F t x ∂conjugateKernelMeasure g K T p t) := by
    have hKc : Continuous (fun x => K p T x t) :=
      (hK.smooth.contMDiff_spatial (hsub' ht).1 (hsub ht).2 le_rfl).continuous.comp
        (continuous_const.prodMk continuous_id)
    have hFc : Continuous (F t) := continuousOn_univ.mp (hF.uncurry_left t ht)
    have heq : (fun x => ENNReal.ofReal (f (t, x))) =
        fun x => ENNReal.ofReal (K p T x t) * ENNReal.ofReal (F t x) := by
      funext x
      rw [show f (t, x) = F t x * K p T x t from
        Set.indicator_of_mem (show (t, x) ∈ Icc a b ×ˢ (univ : Set M) from
          ⟨ht, mem_univ x⟩) _]
      rw [ENNReal.ofReal_mul (hF0 t ht x), mul_comm]
    let _ : IsProbabilityMeasure (conjugateKernelMeasure g K T p t) :=
      hK.isProbabilityMeasure_conjugate (hsub' ht).1 (hsub' ht).2 le_rfl p
    have hj := lintegral_withDensity_eq_lintegral_mul (sliceVolume g t)
      hKc.measurable.ennreal_ofReal hFc.measurable.ennreal_ofReal
    simp only [Pi.mul_apply] at hj
    have hν : (∫⁻ x, ENNReal.ofReal (F t x) ∂conjugateKernelMeasure g K T p t) =
        ∫⁻ x, ENNReal.ofReal (K p T x t) * ENNReal.ofReal (F t x) ∂sliceVolume g t := by
      rw [conjugateKernelMeasure_of_lt g K (hsub ht).2]
      exact hj
    calc
      _ = ∫⁻ x, ENNReal.ofReal (K p T x t) * ENNReal.ofReal (F t x) ∂sliceVolume g t := by
        rw [heq]
        rfl
      _ = ∫⁻ x, ENNReal.ofReal (F t x) ∂conjugateKernelMeasure g K T p t := hν.symm
      _ = _ := (ofReal_integral_eq_lintegral_ofReal
        (hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (ae_of_all _ (hF0 t ht))).symm
  have heq : (∫⁻ t in Icc a b, ∫⁻ x, ENNReal.ofReal (f (t, x))
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) =
        ∫⁻ t in Icc a b, ENNReal.ofReal
          (∫ x, F t x ∂conjugateKernelMeasure g K T p t) :=
    lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc hslice)
  change (∫⁻ t in Icc a b, ∫⁻ x, ENNReal.ofReal (f (t, x))
    ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) = _
  rw [heq]
  have hc := hK.continuousOn_conjugate_moving_integral hg
    (hca.trans_le (hab.trans hbT.le)) le_rfl p hsub' F hF
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => integral_nonneg (hF0 t ht)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

omit [I.Boundaryless] in
/-- The actual ordinary charge is finite, including when it vanishes. -/
theorem IsEvolvingHeatKernel.conjugateSpacetimeChargeMeasure_isFiniteMeasure
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {c T a b : ℝ}
    (hK : IsEvolvingHeatKernel g c T K) (hg : MetricFamilyLocallySmoothOn g c T)
    (hca : c < a) (hab : a ≤ b) (hbT : b < T) (p : M)
    (F : ℝ → M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hF0 : ∀ t ∈ Icc a b, ∀ x, 0 ≤ F t x) :
    IsFiniteMeasure (conjugateSpacetimeChargeMeasure g K T p a b F) := by
  constructor
  rw [hK.conjugateSpacetimeChargeMeasure_univ hg hca hab hbT p F hF hF0]
  exact ENNReal.ofReal_lt_top
end RicciFlow.Analysis.Heat.Evolving
