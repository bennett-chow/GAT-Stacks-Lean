/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.AdaptedChart
import RicciFlow.Analysis.Integration.Measure.ParametricWeight
import RicciFlow.Analysis.Integration.Measure.EuclideanSliceContinuity

/-! # Continuous reciprocal-gradient level integrals for compact chart weights -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Analysis.Integration.Measure
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (d : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := borel _
private local instance (d : ℕ) : BorelSpace (EuclideanSpace ℝ (Fin d)) := ⟨rfl⟩

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private theorem inverse_chart_injective
    (c : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      M (EuclideanSpace ℝ (Fin (n + 1))) ∞)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ c.target) :
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I c.symm y) := by
  let L := (c.symm.isLocalDiffeomorphAt
    𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞ hy).mfderivToContinuousLinearEquiv (by simp)
  exact L.injective

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem slice_inverseGradient_weight
    (g : SmoothRiemannianMetric I M)
    (c : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      M (EuclideanSpace ℝ (Fin (n + 1))) ∞)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hcoord : ∀ y ∈ c.target, f (c.symm y) = y 0)
    (W : M → ℝ) (s : ℝ) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ sliceDomain ⟨c.target, c.open_target⟩ s) :
    immersionDensity g (fun z => c.symm (euclideanSlice s z)) z *
      (W (c.symm (euclideanSlice s z)) /
        Real.sqrt (g.inner (c.symm (euclideanSlice s z))
          (gradientFun g f (c.symm (euclideanSlice s z)))
          (gradientFun g f (c.symm (euclideanSlice s z))))) =
      parametricWeight g c.symm W (euclideanSlice s z) := by
  have hd := immersionDensity_sliceParametrization g ⟨c.target, c.open_target⟩
    c.symm.contMDiffOn s hz
  have hd' : immersionDensity g (fun z => c.symm (euclideanSlice s z)) z =
      tangentialParametricDensity g c.symm (euclideanSlice s z) := hd
  have he := immersionDensity_mul_gradient_eq_tangential g ⟨c.target, c.open_target⟩
    c.symm.contMDiffOn hcoord hz (hf.mdifferentiable (by simp) _)
    (inverse_chart_injective c hz)
  have hp := metricGradientNorm_pos_on_adapted_chart g c hf hcoord (c.symm.map_source hz)
  have hz' : euclideanSlice s z ∈ c.symm.source := hz
  rw [hd', ← he, parametricWeight, Set.indicator_of_mem hz']
  field_simp [hp.ne']

omit [I.Boundaryless] in
/-- Actual reciprocal-gradient level integration for a chart-supported weight
is exactly a Euclidean slice integral of its actual coordinate-volume weight. -/
theorem integral_level_inverseGradient_eq_parametricWeight
    (g : SmoothRiemannianMetric I M)
    (c : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      M (EuclideanSpace ℝ (Fin (n + 1))) ∞)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hcoord : ∀ y ∈ c.target, f (c.symm y) = y 0)
    (W : M → ℝ) (hs : tsupport W ⊆ c.source) (s : ℝ) :
    (∫ x in {x | f x = s}, W x /
      Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))
        ∂riemannianHausdorffMeasure g n) =
      ∫ z : EuclideanSpace ℝ (Fin n), parametricWeight g c.symm W (euclideanSlice s z) := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨c.target, c.open_target⟩
  let V := sliceDomain U s
  let ψ : EuclideanSpace ℝ (Fin n) → M := fun z => c.symm (euclideanSlice s z)
  have hψ := contMDiffOn_sliceParametrization U c.symm.contMDiffOn s
  have hemb := isEmbedding_sliceParametrization U
    c.symm.toOpenPartialHomeomorph.isEmbedding_restrict s
  have hi (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ V) :=
    mfderiv_sliceParametrization_injective U c.symm.contMDiffOn
      (fun _ hy => inverse_chart_injective c hy) s hz
  have himage : ψ '' (V : Set _) = c.source ∩ {x | f x = s} := by
    have h := image_sliceParametrization_eq_level U c.symm f hcoord s
    have he : c.symm '' c.target = c.source := c.symm.image_source_eq_target
    simpa only [U, TopologicalSpace.Opens.coe_mk, he] using h
  have hzero (x : M) (hx : x ∈ {x | f x = s} \ (c.source ∩ {x | f x = s})) :
      W x / Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) = 0 := by
    have hw : W x = 0 := by
      by_contra h
      exact hx.2 ⟨hs (subset_tsupport W h), hx.1⟩
    rw [hw, zero_div]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (isClosed_eq hf.continuous continuous_const).measurableSet inter_subset_right hzero,
    ← himage, integral_hausdorff_image_eq_immersionDensity g V ψ hψ hemb hi]
  rw [← integral_indicator V.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ V
  · rw [Set.indicator_of_mem hz]
    exact slice_inverseGradient_weight g c hf hcoord W s hz
  · have hzc : euclideanSlice s z ∉ c.symm.source := hz
    rw [Set.indicator_of_notMem hz, parametricWeight, Set.indicator_of_notMem hzc]

omit [I.Boundaryless] in
/-- Compact chart-supported weights are integrable on every actual level,
including levels outside the chart image. -/
theorem integrableOn_level_inverseGradient_of_chart_support
    (g : SmoothRiemannianMetric I M)
    (c : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      M (EuclideanSpace ℝ (Fin (n + 1))) ∞)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hcoord : ∀ y ∈ c.target, f (c.symm y) = y 0)
    {W : M → ℝ} (hW : Continuous W) (hK : HasCompactSupport W)
    (hs : tsupport W ⊆ c.source) (s : ℝ) :
    IntegrableOn (fun x => W x /
      Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))
      {x | f x = s} (riemannianHausdorffMeasure g n) := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨c.target, c.open_target⟩
  let V := sliceDomain U s
  let ψ : EuclideanSpace ℝ (Fin n) → M := fun z => c.symm (euclideanSlice s z)
  have hψ := contMDiffOn_sliceParametrization U c.symm.contMDiffOn s
  have hemb := isEmbedding_sliceParametrization U
    c.symm.toOpenPartialHomeomorph.isEmbedding_restrict s
  have hi (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ V) :=
    mfderiv_sliceParametrization_injective U c.symm.contMDiffOn
      (fun _ hy => inverse_chart_injective c hy) s hz
  have himage : ψ '' (V : Set _) = c.source ∩ {x | f x = s} := by
    have h := image_sliceParametrization_eq_level U c.symm f hcoord s
    have he : c.symm '' c.target = c.source := c.symm.image_source_eq_target
    simpa only [U, TopologicalSpace.Opens.coe_mk, he] using h
  have hzero (x : M) (hx : x ∈ {x | f x = s} \ (c.source ∩ {x | f x = s})) :
      W x / Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) = 0 := by
    have hw : W x = 0 := by
      by_contra h
      exact hx.2 ⟨hs (subset_tsupport W h), hx.1⟩
    rw [hw, zero_div]
  obtain ⟨hp, hpc⟩ := continuous_hasCompactSupport_parametricWeight g c.symm hW hK hs
  have hslice := (integrable_euclideanSlice hp hpc s).integrableOn (s := (V : Set _))
  have hweighted : IntegrableOn (fun z => immersionDensity g ψ z *
      (W (ψ z) / Real.sqrt (g.inner (ψ z) (gradientFun g f (ψ z))
        (gradientFun g f (ψ z))))) V := by
    apply hslice.congr
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with z hz
    exact (slice_inverseGradient_weight g c hf hcoord W s hz).symm
  have hsource := (integrableOn_hausdorff_image_iff_immersionDensity g V ψ hψ hemb hi
    (fun x => W x / Real.sqrt (g.inner x (gradientFun g f x)
      (gradientFun g f x)))).mpr hweighted
  rw [himage] at hsource
  exact hsource.of_forall_sdiff_eq_zero
    (isClosed_eq hf.continuous continuous_const).measurableSet hzero

omit [I.Boundaryless] in
/-- Compact continuous chart-supported weights have continuous actual
reciprocal-gradient level integrals through all levels. -/
theorem continuous_level_inverseGradient_of_chart_support
    (g : SmoothRiemannianMetric I M)
    (c : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      M (EuclideanSpace ℝ (Fin (n + 1))) ∞)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hcoord : ∀ y ∈ c.target, f (c.symm y) = y 0)
    {W : M → ℝ} (hW : Continuous W) (hK : HasCompactSupport W)
    (hs : tsupport W ⊆ c.source) :
    Continuous (fun s : ℝ => ∫ x in {x | f x = s}, W x /
      Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))
        ∂riemannianHausdorffMeasure g n) := by
  obtain ⟨hp, hpc⟩ := continuous_hasCompactSupport_parametricWeight g c.symm hW hK hs
  have h := continuous_integral_euclideanSlice hp hpc
  simpa only [integral_level_inverseGradient_eq_parametricWeight g c hf hcoord W hs] using h

end RicciFlow.Analysis.Manifold.Coarea
