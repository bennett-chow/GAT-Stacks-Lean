/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.OpenEuclideanVolume
import RicciFlow.Analysis.Integration.Measure.RiemannianImmersionArea

/-! # Actual parametric hypersurface area in arbitrary codimension -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Analysis.Integration.Measure
variable {m n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin m)) := borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin m)) := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))) :
    MeasurableSpace U := MeasurableSpace.comap Subtype.val (borel _)
private local instance (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))) :
    BorelSpace U := Subtype.borelSpace _

/-- The actual metric Gram density of a parametrization, using its actual
manifold derivative and the standard Euclidean parameter basis. -/
def immersionDensity (g : SmoothRiemannianMetric I M)
    (ψ : EuclideanSpace ℝ (Fin m) → M) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (Matrix.of fun i j : Fin m => g.inner (ψ y)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ψ y (EuclideanSpace.single i 1))
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ψ y (EuclideanSpace.single j 1))).det

/-- The normalized chart density on an open Euclidean domain is continuous
throughout that domain, since its preferred tangent frame is the identity. -/
theorem continuous_openEuclidean_chartDensity
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (G : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) U) (p : U) :
    Continuous (RicciFlow.Analysis.Manifold.Coarea.euclideanChartDensity G p) := by
  rw [continuous_iff_continuousAt]
  intro x
  have he : RicciFlow.Analysis.Manifold.Coarea.euclideanChartDensity G p =
      RicciFlow.Analysis.Manifold.Coarea.euclideanChartDensity G x := by
    funext y
    rw [euclideanChartDensity_openEuclidean, euclideanChartDensity_openEuclidean]
  rw [he]
  exact continuousAt_euclideanChartDensity_center G x

omit [T2Space M] [SigmaCompactSpace M] in
/-- The actual pullback metric has exactly the actual parametrization's Gram
density in its open Euclidean domain. -/
theorem pullback_openEuclidean_chartDensity
    (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin m) → M)
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ∞ (fun x : U => ψ x))
    (hi : ∀ x : U, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I (fun x : U => ψ x) x)) (p x : U) :
    RicciFlow.Analysis.Manifold.Coarea.euclideanChartDensity
      (g.pullback (fun x : U => ψ x) hf hi) p x = immersionDensity g ψ x := by
  rw [euclideanChartDensity_openEuclidean]
  unfold immersionDensity
  congr 2
  ext i j
  change g.inner (ψ x)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I (fun x : U => ψ x) x
      (EuclideanSpace.single i 1))
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I (fun x : U => ψ x) x
      (EuclideanSpace.single j 1)) = _
  exact congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] TangentSpace I (ψ x) =>
    g.inner (ψ x) (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1)))
      (mfderiv_restrict_open ψ U x)

omit [T2Space M] [SigmaCompactSpace M] in
/-- The actual immersion density is continuous on its smooth immersion domain. -/
theorem continuousOn_immersionDensity
    (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin m) → M)
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ∞ ψ U)
    (himm : ∀ y ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ψ y)) :
    ContinuousOn (immersionDensity g ψ) U := by
  by_cases hU : (U : Set (EuclideanSpace ℝ (Fin m))).Nonempty
  · obtain ⟨y, hy⟩ := hU
    let p : U := ⟨y, hy⟩
    have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ∞ (fun x : U => ψ x) := by
      intro x
      exact ((hψ x x.property).contMDiffAt (U.isOpen.mem_nhds x.property)).comp x
        (contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (U := U) x)
    have hi (x : U) : Function.Injective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I (fun x : U => ψ x) x) := by
      rw [mfderiv_restrict_open]
      exact himm x x.property
    have hc := continuous_openEuclidean_chartDensity U
      (g.pullback (fun x : U => ψ x) hf hi) p
    have he : (fun x : U => immersionDensity g ψ x) =
        RicciFlow.Analysis.Manifold.Coarea.euclideanChartDensity
          (g.pullback (fun x : U => ψ x) hf hi) p := by
      funext x
      exact (pullback_openEuclidean_chartDensity g U ψ hf hi p x).symm
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : U => immersionDensity g ψ x)
    rw [he]
    exact hc
  · rw [Set.not_nonempty_iff_eq_empty.mp hU]
    exact continuousOn_empty _

/-- Actual ambient normalized Hausdorff area of a smooth embedded
parametrization is the integral of its actual Gram density. The parameter
piece is arbitrary measurable, not necessarily compact or finite in measure. -/
theorem hausdorff_image_eq_lintegral_immersionDensity
    (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin m) → M)
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ∞ ψ U)
    (hemb : Topology.IsEmbedding (fun x : U => ψ x))
    (himm : ∀ y ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ψ y))
    {T : Set (EuclideanSpace ℝ (Fin m))} (hT : MeasurableSet T) (hTU : T ⊆ U) :
    riemannianHausdorffMeasure g m (ψ '' T) =
      ∫⁻ y in T, ENNReal.ofReal (immersionDensity g ψ y) := by
  classical
  by_cases hTe : T = ∅
  · simp only [hTe, image_empty, measure_empty, Measure.restrict_empty, lintegral_zero_measure]
  obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr hTe
  let p : U := ⟨y₀, hTU hy₀⟩
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let f : U → M := fun x => ψ x
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ∞ f := by
    intro x
    exact ((hψ x x.property).contMDiffAt (U.isOpen.mem_nhds x.property)).comp x
      (contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (U := U) x)
  have hi (x : U) : Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I f x) := by
    rw [mfderiv_restrict_open]
    exact himm x x.property
  let G := g.pullback f hf hi
  let S : Set U := Subtype.val ⁻¹' T
  have hS : MeasurableSet S := continuous_subtype_val.measurable hT
  have hval : (Subtype.val : U → EuclideanSpace ℝ (Fin m)) '' S = T := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨⟨y, hTU hy⟩, hy, rfl⟩
  have himage : f '' S = ψ '' T := by
    rw [← hval, image_image]
  rw [← himage, ← image_riemannianVolumeMeasure_eq_hausdorff G g hf hemb
    (by intro x v w; rfl) S, riemannianVolumeMeasure_openEuclidean U G p hS, hval]
  apply setLIntegral_congr_fun hT
  intro y hy
  have hinv : (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) p).symm y =
      (⟨y, hTU hy⟩ : U) := by
    have hx : (⟨y, hTU hy⟩ : U) ∈
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) p).source := by
      rw [extChartAt_openEuclidean_source]; trivial
    exact (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) p).left_inv hx
  have hden (x : U) : Real.sqrt (Matrix.of fun i j : Fin m =>
      G.inner x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det =
        immersionDensity g ψ x := by
    rw [← euclideanChartDensity_openEuclidean U G p x]
    exact pullback_openEuclidean_chartDensity g U ψ hf hi p x
  dsimp only
  rw [hden]
  exact congrArg (fun x : U => ENNReal.ofReal (immersionDensity g ψ x)) hinv

/-- Exact pushforward of the actual Gram-weighted parameter measure to
ambient area on the embedded image. -/
theorem map_parameter_density_eq_hausdorff_restrict
    (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin m) → M)
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ∞ ψ U)
    (hemb : Topology.IsEmbedding (fun x : U => ψ x))
    (himm : ∀ y ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ψ y)) :
    ((volume.withDensity (fun y => ENNReal.ofReal (immersionDensity g ψ y))).comap
      (Subtype.val : U → EuclideanSpace ℝ (Fin m))).map (fun x : U => ψ x) =
      (riemannianHausdorffMeasure g m).restrict (ψ '' (U : Set _)) := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have hr : MeasurableSet (range (fun x : U => ψ x)) := by
    obtain ⟨C, hC, hcover⟩ := isSigmaCompact_range hemb.continuous
    rw [← hcover]
    exact MeasurableSet.iUnion (fun i => (hC i).measurableSet)
  have hf := hemb.measurableEmbedding hr
  have hv : MeasurableEmbedding (Subtype.val : U → EuclideanSpace ℝ (Fin m)) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  apply Measure.ext
  intro S hS
  rw [hf.map_apply, hv.comap_apply, withDensity_apply _
    (hv.measurableSet_image' (hf.measurable hS)), Measure.restrict_apply hS]
  have hT : MeasurableSet ((Subtype.val : U → EuclideanSpace ℝ (Fin m)) ''
      ((fun x : U => ψ x) ⁻¹' S)) := hv.measurableSet_image' (hf.measurable hS)
  have hTU : (Subtype.val : U → EuclideanSpace ℝ (Fin m)) ''
      ((fun x : U => ψ x) ⁻¹' S) ⊆ U := by
    rintro y ⟨x, _, rfl⟩
    exact x.property
  have he : ψ '' ((Subtype.val : U → EuclideanSpace ℝ (Fin m)) ''
      ((fun x : U => ψ x) ⁻¹' S)) = S ∩ ψ '' (U : Set _) := by
    ext z
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨hx, ⟨x, x.property, rfl⟩⟩
    · rintro ⟨hz, y, hy, rfl⟩
      exact ⟨y, ⟨⟨y, hy⟩, hz, rfl⟩, rfl⟩
  rw [← he]
  exact (hausdorff_image_eq_lintegral_immersionDensity g U ψ hψ hemb himm hT hTU).symm

/-- Nonnegative weighted integration on the actual embedded image uses the
actual Gram density. Arbitrary nonnegative weights are allowed; no boundedness
or finite-area hypothesis is introduced. -/
theorem lintegral_hausdorff_image_eq_immersionDensity
    (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin m) → M)
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ∞ ψ U)
    (hemb : Topology.IsEmbedding (fun x : U => ψ x))
    (himm : ∀ y ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ψ y)) (w : M → ℝ≥0∞) :
    ∫⁻ x in ψ '' (U : Set _), w x ∂riemannianHausdorffMeasure g m =
      ∫⁻ y in U, ENNReal.ofReal (immersionDensity g ψ y) * w (ψ y) := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have hr : MeasurableSet (range (fun x : U => ψ x)) := by
    obtain ⟨C, hC, hcover⟩ := isSigmaCompact_range hemb.continuous
    rw [← hcover]
    exact MeasurableSet.iUnion (fun i => (hC i).measurableSet)
  have hf := hemb.measurableEmbedding hr
  rw [← map_parameter_density_eq_hausdorff_restrict g U ψ hψ hemb himm,
    hf.lintegral_map]
  have hv : MeasurableEmbedding (Subtype.val : U → EuclideanSpace ℝ (Fin m)) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  rw [← hv.lintegral_map (fun y => w (ψ y)), hv.map_comap]
  have hrange : range (Subtype.val : U → EuclideanSpace ℝ (Fin m)) = (U : Set _) := by
    ext y
    simp
  rw [hrange, restrict_withDensity U.isOpen.measurableSet]
  have hD : AEMeasurable (fun y => ENNReal.ofReal (immersionDensity g ψ y))
      (volume.restrict (U : Set _)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_immersionDensity g U ψ hψ himm)).aemeasurable U.isOpen.measurableSet
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hD
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _

/-- Real weighted integration on the actual embedded image uses its actual Gram
density, with the same convention for nonintegrable Bochner integrals. -/
theorem integral_hausdorff_image_eq_immersionDensity
    (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin m) → M)
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ∞ ψ U)
    (hemb : Topology.IsEmbedding (fun x : U => ψ x))
    (himm : ∀ y ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ψ y)) (w : M → ℝ) :
    ∫ x in ψ '' (U : Set _), w x ∂riemannianHausdorffMeasure g m =
      ∫ y in U, immersionDensity g ψ y * w (ψ y) := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have hr : MeasurableSet (range (fun x : U => ψ x)) := by
    obtain ⟨C, hC, hcover⟩ := isSigmaCompact_range hemb.continuous
    rw [← hcover]
    exact MeasurableSet.iUnion (fun i => (hC i).measurableSet)
  have hf := hemb.measurableEmbedding hr
  rw [← map_parameter_density_eq_hausdorff_restrict g U ψ hψ hemb himm,
    hf.integral_map]
  have hv : MeasurableEmbedding (Subtype.val : U → EuclideanSpace ℝ (Fin m)) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  rw [← hv.integral_map (fun y => w (ψ y)), hv.map_comap]
  have hrange : range (Subtype.val : U → EuclideanSpace ℝ (Fin m)) = (U : Set _) := by
    ext y
    simp
  rw [hrange, restrict_withDensity U.isOpen.measurableSet]
  have hD : AEMeasurable (fun y => ENNReal.ofReal (immersionDensity g ψ y))
      (volume.restrict (U : Set _)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_immersionDensity g U ψ hψ himm)).aemeasurable U.isOpen.measurableSet
  rw [integral_withDensity_eq_integral_toReal_smul₀ hD
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  congr 1
  funext y
  rw [ENNReal.toReal_ofReal (show 0 ≤ immersionDensity g ψ y from Real.sqrt_nonneg _)]
  rfl

/-- Integrability on the actual embedded image is equivalent to integrability
of the Gram-weighted parameter observable. -/
theorem integrableOn_hausdorff_image_iff_immersionDensity
    (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin m) → M)
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ∞ ψ U)
    (hemb : Topology.IsEmbedding (fun x : U => ψ x))
    (himm : ∀ y ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ψ y)) (w : M → ℝ) :
    IntegrableOn w (ψ '' (U : Set _)) (riemannianHausdorffMeasure g m) ↔
      IntegrableOn (fun y => immersionDensity g ψ y * w (ψ y)) U := by
  simp only [IntegrableOn]
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have hr : MeasurableSet (range (fun x : U => ψ x)) := by
    obtain ⟨C, hC, hcover⟩ := isSigmaCompact_range hemb.continuous
    rw [← hcover]
    exact MeasurableSet.iUnion (fun i => (hC i).measurableSet)
  have hf := hemb.measurableEmbedding hr
  rw [← map_parameter_density_eq_hausdorff_restrict g U ψ hψ hemb himm,
    hf.integrable_map_iff]
  have hv : MeasurableEmbedding (Subtype.val : U → EuclideanSpace ℝ (Fin m)) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  simp only [Function.comp_def]
  refine (hv.integrable_map_iff (μ :=
    (volume.withDensity (fun y => ENNReal.ofReal (immersionDensity g ψ y))).comap
      (Subtype.val : U → EuclideanSpace ℝ (Fin m))) (g := fun y => w (ψ y))).symm.trans ?_
  rw [hv.map_comap]
  have hrange : range (Subtype.val : U → EuclideanSpace ℝ (Fin m)) = (U : Set _) := by
    ext y
    simp
  rw [hrange, restrict_withDensity U.isOpen.measurableSet]
  have hD : AEMeasurable (fun y => ENNReal.ofReal (immersionDensity g ψ y))
      (volume.restrict (U : Set _)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_immersionDensity g U ψ hψ himm)).aemeasurable U.isOpen.measurableSet
  rw [integrable_withDensity_iff_integrable_smul₀' hD
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [immersionDensity, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul]

end RicciFlow.Analysis.Integration.Measure
