/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ConjugateSpacetimeCharge

/-! # Set values of the ordinary conjugate spacetime charge

Tonelli over the actual changing Riemannian volumes identifies the charge of a
measurable spacetime set with the time integral of the moving conjugate-kernel
integrals of the restricted density.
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

omit [I.Boundaryless] in
/-- The charge of a measurable spacetime set is the time integral over the
band of the moving conjugate-kernel integrals of the restricted density. -/
theorem IsEvolvingHeatKernel.conjugateSpacetimeChargeMeasure_apply
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {c T a b : ℝ}
    (hK : IsEvolvingHeatKernel g c T K) (hg : MetricFamilyLocallySmoothOn g c T)
    (hca : c < a) (hbT : b < T) (p : M)
    (F : ℝ → M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hF0 : ∀ t ∈ Icc a b, ∀ x, 0 ≤ F t x)
    (U : Set (M × ℝ)) (hU : MeasurableSet U) :
    conjugateSpacetimeChargeMeasure g K T p a b F U =
      ∫⁻ t in Icc a b, ∫⁻ x, U.indicator (fun z => ENNReal.ofReal (F z.2 z.1)) (x, t)
        ∂conjugateKernelMeasure g K T p t := by
  classical
  let f : ℝ × M → ℝ := (Icc a b ×ˢ univ).indicator
    (fun z : ℝ × M => F z.1 z.2 * K p T z.2 z.1)
  have hm := hK.measurable_conjugateSpacetimeChargeDensity hca.le hbT p F hF
  have hsub : Icc a b ⊆ Ioo c T := fun t ht =>
    ⟨hca.trans_le ht.1, ht.2.trans_lt hbT⟩
  have hsub' : Icc a b ⊆ Icc c T := hsub.trans Ioo_subset_Icc_self
  have hmetric := hg.contMDiffOn.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hU' : MeasurableSet (Prod.swap ⁻¹' U : Set (ℝ × M)) := measurable_swap hU
  rw [conjugateSpacetimeChargeMeasure, Measure.map_apply measurable_swap hU,
    withDensity_apply _ hU', ← lintegral_indicator hU']
  rw [lintegral_riemannianSpacetimeMeasure (g a) g isOpen_Ioo hmetric hsub _ (hm.indicator hU')]
  refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
  have hKc : Continuous (fun x => K p T x t) :=
    (hK.smooth.contMDiff_spatial (hsub' ht).1 (hsub ht).2 le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hFc : Continuous (F t) := continuousOn_univ.mp (hF.uncurry_left t ht)
  have hGm : Measurable (fun x => U.indicator (fun z => ENNReal.ofReal (F z.2 z.1)) (x, t)) := by
    have h1 : Measurable (fun x : M => (x, t)) := measurable_prodMk_right
    have h2 := hFc.measurable.ennreal_ofReal.indicator (h1 hU)
    convert h2 using 1
    funext x
    by_cases hx : (x, t) ∈ U
    · rw [Set.indicator_of_mem (show x ∈ (fun x : M => (x, t)) ⁻¹' U from hx),
        Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (show x ∉ (fun x : M => (x, t)) ⁻¹' U from hx),
        Set.indicator_of_notMem hx]
  have heq : (fun x => (Prod.swap ⁻¹' U).indicator (fun z => ENNReal.ofReal (f z)) (t, x)) =
      fun x => ENNReal.ofReal (K p T x t) *
        U.indicator (fun z => ENNReal.ofReal (F z.2 z.1)) (x, t) := by
    funext x
    have hfx : f (t, x) = F t x * K p T x t :=
      Set.indicator_of_mem (show (t, x) ∈ Icc a b ×ˢ (univ : Set M) from
        ⟨ht, mem_univ x⟩) _
    by_cases hx : (x, t) ∈ U
    · rw [Set.indicator_of_mem (show (t, x) ∈ Prod.swap ⁻¹' U from hx),
        Set.indicator_of_mem hx, hfx, ENNReal.ofReal_mul (hF0 t ht x), mul_comm]
    · rw [Set.indicator_of_notMem (show (t, x) ∉ Prod.swap ⁻¹' U from hx),
        Set.indicator_of_notMem hx, mul_zero]
  have hj := lintegral_withDensity_eq_lintegral_mul (sliceVolume g t)
    hKc.measurable.ennreal_ofReal hGm
  simp only [Pi.mul_apply] at hj
  beta_reduce
  rw [conjugateKernelMeasure_of_lt g K (hsub ht).2, hj]
  exact congrArg (fun φ : M → ℝ≥0∞ => ∫⁻ x, φ x ∂sliceVolume g t) heq

omit [I.Boundaryless] in
/-- A lower bound for the charge of a measurable set by any measurable
minorant of the restricted density on a subwindow of the band. -/
theorem IsEvolvingHeatKernel.conjugateSpacetimeChargeMeasure_apply_ge_lintegral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {c T a b : ℝ}
    (hK : IsEvolvingHeatKernel g c T K) (hg : MetricFamilyLocallySmoothOn g c T)
    (hca : c < a) (hbT : b < T) (p : M)
    (F : ℝ → M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hF0 : ∀ t ∈ Icc a b, ∀ x, 0 ≤ F t x)
    (U : Set (M × ℝ)) (hU : MeasurableSet U) {s d : ℝ} (hsd : Icc s d ⊆ Icc a b)
    (G : M × ℝ → ℝ≥0∞)
    (hGU : ∀ z : M × ℝ, z.2 ∈ Icc s d →
      G z ≤ U.indicator (fun z => ENNReal.ofReal (F z.2 z.1)) z) :
    (∫⁻ t in Icc s d, ∫⁻ x, G (x, t) ∂conjugateKernelMeasure g K T p t) ≤
      conjugateSpacetimeChargeMeasure g K T p a b F U := by
  rw [hK.conjugateSpacetimeChargeMeasure_apply hg hca hbT p F hF hF0 U hU]
  calc
    (∫⁻ t in Icc s d, ∫⁻ x, G (x, t) ∂conjugateKernelMeasure g K T p t) ≤
        ∫⁻ t in Icc s d, ∫⁻ x, U.indicator (fun z => ENNReal.ofReal (F z.2 z.1)) (x, t)
          ∂conjugateKernelMeasure g K T p t :=
      setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun t ht =>
        lintegral_mono fun x => hGU (x, t) ht)
    _ ≤ _ := lintegral_mono_set hsd

omit [I.Boundaryless] in
/-- Lintegral of a measurable spacetime function against the ordinary
conjugate charge, by Tonelli over the changing Riemannian volumes. -/
theorem IsEvolvingHeatKernel.lintegral_conjugateSpacetimeChargeMeasure
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {c T a b : ℝ}
    (hK : IsEvolvingHeatKernel g c T K) (hg : MetricFamilyLocallySmoothOn g c T)
    (hca : c < a) (hbT : b < T) (p : M)
    (F : ℝ → M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (G : M × ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z, G z ∂conjugateSpacetimeChargeMeasure g K T p a b F =
      ∫⁻ t in Icc a b, ∫⁻ x, ENNReal.ofReal (F t x * K p T x t) * G (x, t)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t) := by
  classical
  have hm := hK.measurable_conjugateSpacetimeChargeDensity hca.le hbT p F hF
  have hsub : Icc a b ⊆ Ioo c T := fun t ht =>
    ⟨hca.trans_le ht.1, ht.2.trans_lt hbT⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hGs : Measurable (fun z : ℝ × M => G z.swap) := hG.comp measurable_swap
  rw [conjugateSpacetimeChargeMeasure, lintegral_map hG measurable_swap,
    lintegral_withDensity_eq_lintegral_mul _ hm hGs,
    lintegral_riemannianSpacetimeMeasure (g a) g isOpen_Ioo hmetric hsub _ (hm.mul hGs)]
  refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_)
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, Prod.swap_prod_mk]
  rw [Set.indicator_of_mem (show (t, x) ∈ Icc a b ×ˢ (univ : Set M) from ⟨ht, mem_univ x⟩)]

end RicciFlow.Analysis.Heat.Evolving
