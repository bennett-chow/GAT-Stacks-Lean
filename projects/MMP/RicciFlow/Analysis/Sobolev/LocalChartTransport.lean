/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.WeakChartTest
import DifferentialGeometry.Analysis.Integration.Measure.ChartIntegral
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Integrability
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-!
# Local chart transport of an intrinsic weak gradient

On a relatively compact open subset of a chart, the canonical covariant coordinate
components of an intrinsic weak gradient are Euclidean weak partial derivatives.
All integrability uses the Riemannian volume and metric norm; the manifold need
not be compact and no boundary condition on the smaller chart domain is asserted.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [T2Space M] [SigmaCompactSpace M]

private lemma chartPushedRaw_memLp
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g)) (α : M) {O : Set Eucl}
    (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    MemLp (Chart.chartPushedRaw I α u) 2 (volume.restrict O) := by
  let U := hu.toLp u
  have h₁ := chartRestrictionLp_coeFn g α hO hOc hOs 2 U
  have h₂ := ae_chartInverse_of_ae g α hO hOc hOs hu.coeFn_toLp
  apply MemLp.ae_eq (hf_Lp := Lp.memLp (chartRestrictionLp g α hO hOc hOs 2 U))
  filter_upwards [h₁, h₂, ae_restrict_mem hO] with z hz₁ hz₂ hz
  rw [hz₁, hz₂, Chart.chartPushedRaw_apply_of_mem α u (hOs (subset_closure hz))]

omit [Module.Finite ℝ E] [T2Space M] [SigmaCompactSpace M] in
private lemma metricNorm_hasCompactSupport
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x => (X x : E))) :
    HasCompactSupport (fun x => Real.sqrt (g.inner x (X x) (X x))) := by
  apply hX.mono
  intro x hx
  contrapose! hx
  have hx' : X x = (0 : TangentSpace I x) := Function.notMem_support.mp hx
  apply Function.notMem_support.mpr
  simp only [hx', map_zero, Real.sqrt_zero]

private lemma pairing_memLp_of_hasCompactSupport
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x => (X x : E))) :
    MemLp (fun x => g.inner x (G x) (X x)) 2 (riemannianVolumeMeasure I M g) := by
  have hcont := Real.continuous_sqrt.comp
    (TangentBundle.continuous_g_inner_of_smooth_sections g X X)
  have hdom : MemLp (fun x => Real.sqrt (g.inner x (X x) (X x)) *
      Real.sqrt (g.inner x (G x) (G x))) 2 (riemannianVolumeMeasure I M g) :=
    (hcont.memLp_top_of_hasCompactSupport
    (metricNorm_hasCompactSupport g X hX) (riemannianVolumeMeasure I M g)).fun_mul hGn
  refine hdom.mono (hG.pairing_aestronglyMeasurable X) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  simpa only [mul_comm] using
    EquivalenceReverse.abs_g_inner_le_sqrt_mul_sqrt g x (G x) (X x)

private lemma pairing_integrable_of_hasCompactSupport
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x => (X x : E))) :
    Integrable (fun x => g.inner x (G x) (X x)) (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hcont := Real.continuous_sqrt.comp
    (TangentBundle.continuous_g_inner_of_smooth_sections g X X)
  have hXn : MemLp (fun x => Real.sqrt (g.inner x (X x) (X x))) 2
      (riemannianVolumeMeasure I M g) :=
    hcont.memLp_of_hasCompactSupport (metricNorm_hasCompactSupport g X hX)
  refine (hGn.integrable_mul hXn).mono' (hG.pairing_aestronglyMeasurable X) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact EquivalenceReverse.abs_g_inner_le_sqrt_mul_sqrt g x (G x) (X x)

private lemma integral_eq_chart_of_compact_support
    (g : SmoothRiemannianMetric I M) (α : M) {f : M → ℝ}
    (hf : Integrable f (riemannianVolumeMeasure I M g))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (chartAt H α).source) :
    (∫ x, f x ∂riemannianVolumeMeasure I M g) =
      ∫ y in (extChartAt I α).target,
        chartDensityOnE g α y * f ((extChartAt I α).symm y) ∂modelHaar (E := E) := by
  have hs' : tsupport f ⊆ (extChartAt I α).source := by
    simpa only [extChartAt_source_eq_chartAt_source] using hs
  have hfchart := (integrable_riemannianVolumeMeasure_iff_chartLocalMeasure_of_tsupport_subset
    g α hc hs').mp hf
  exact integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
    g α hc hs hfchart.aestronglyMeasurable

private lemma chart_pairing_of_compact_support [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (α : M) (i : Fin (Module.finrank ℝ E)) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ (chartAt H α).source) :
    (∫ y in (extChartAt I α).target,
      g.inner ((extChartAt I α).symm y) (G ((extChartAt I α).symm y))
        (chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y)) * scalarOnE (I := I) α φ y
      ∂modelHaar (E := E)) =
      -∫ y in (extChartAt I α).target,
        scalarOnE (I := I) α u y * partialDeriv i (scalarOnE (I := I) α φ) y
        ∂modelHaar (E := E) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let X := weightedChartTest g α i φ hφ hsupp
  have hXφ : tsupport X ⊆ tsupport φ :=
    tsupport_weightedChartTest_subset g α i φ hφ hsupp
  have hXsupport : tsupport X ⊆ (chartAt H α).source := hXφ.trans hsupp
  have hXc : HasCompactSupport (fun x => (X x : E)) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) hXφ
  have hleft := pairing_integrable_of_hasCompactSupport hG hGn X hXc
  have hdiv : MemLp (divergenceG g X) 2 (riemannianVolumeMeasure I M g) :=
    (divergence_g_contMDiff g X).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_divergence_g g hXc)
  have hright : Integrable (fun x => u x * divergenceG g X x)
      (riemannianVolumeMeasure I M g) := hu.integrable_mul hdiv
  have hleftsupport : tsupport (fun x => g.inner x (G x) (X x)) ⊆ tsupport X := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hxX
    have hzero : X x = 0 := image_eq_zero_of_notMem_tsupport hxX
    exact hx (by simp only [hzero, map_zero])
  have hrightsupport : tsupport (fun x => u x * divergenceG g X x) ⊆ tsupport X :=
    tsupport_mul_subset_right.trans (tsupport_divergence_g_subset g X)
  have hweak := hG.pairing_eq X hXc
  rw [integral_eq_chart_of_compact_support g α hleft
      (hXc.of_isClosed_subset (isClosed_tsupport _) hleftsupport)
      (hleftsupport.trans hXsupport),
    integral_eq_chart_of_compact_support g α hright
      (hXc.of_isClosed_subset (isClosed_tsupport _) hrightsupport)
      (hrightsupport.trans hXsupport)] at hweak
  have hleft_eq : (∫ y in (extChartAt I α).target,
      chartDensityOnE g α y * g.inner ((extChartAt I α).symm y)
        (G ((extChartAt I α).symm y)) (X ((extChartAt I α).symm y)) ∂modelHaar (E := E)) =
      ∫ y in (extChartAt I α).target,
        g.inner ((extChartAt I α).symm y) (G ((extChartAt I α).symm y))
          (chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y)) * scalarOnE (I := I) α φ y
        ∂modelHaar (E := E) := by
    apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
    intro y hy
    have hyB : (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source_eq_chartAt_source]
        using (extChartAt I α).map_target hy
    simp only [X, weightedChartTest_apply, map_smul, smul_eq_mul, chartDensityOnE, scalarOnE]
    rw [← mul_assoc, mul_div_cancel₀ _ (chartDensity_pos g α hyB).ne', mul_comm]
  have hright_eq : (∫ y in (extChartAt I α).target,
      chartDensityOnE g α y * (u ((extChartAt I α).symm y) *
        divergenceG g X ((extChartAt I α).symm y)) ∂modelHaar (E := E)) =
      ∫ y in (extChartAt I α).target,
        scalarOnE (I := I) α u y * partialDeriv i (scalarOnE (I := I) α φ) y
        ∂modelHaar (E := E) := by
    apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
    intro y hy
    have hyM : (extChartAt I α).symm y ∈ (chartAt H α).source := by
      simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target hy
    have hyB : (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hyM
    dsimp only
    rw [show divergenceG g X ((extChartAt I α).symm y) = _ from
      divergence_weightedChartTest g α i φ hφ hsupp hyM,
      (extChartAt I α).right_inv hy]
    dsimp only [chartDensityOnE, scalarOnE]
    rw [mul_left_comm, mul_div_cancel₀ _ (chartDensity_pos g α hyB).ne']
  rw [hleft_eq, hright_eq] at hweak
  exact hweak

private lemma chartComponent_memLp
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (α : M) (i : Fin (Module.finrank ℝ E)) {O : Set Eucl}
    (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    MemLp (Chart.chartPushedRaw I α
      (fun x => g.inner x (G x) (chartBasisVecFiber (I := I) α i x))) 2
      (volume.restrict O) := by
  have ht : (toEuclidean (E := E)).symm '' closure O ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hOs hz
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hw
  let K := (extChartAt I α).symm '' ((toEuclidean (E := E)).symm '' closure O)
  have hK : IsCompact K :=
    (hOc.image (toEuclidean (E := E)).symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) α).mono ht)
  have hKs : K ⊆ (chartAt H α).source := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target (ht hy)
  obtain ⟨η, hη, hηc, hηone, hηs, _⟩ :=
    DifferentialGeometry.Analysis.exists_mfd_bump (I := I) hK (chartAt H α).open_source hKs
  let T := trivializationAt E (TangentSpace I) α
  have hηT : tsupport η ⊆ T.baseSet := by
    simpa only [T, TangentBundle.trivializationAt_baseSet] using hηs
  let Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => η x • chartBasisVecFiber (I := I) α i x,
      hη.contMDiffOn.smul_section_of_tsupport T.open_baseSet hηT
        (chartBasisVec_contMDiffOn α i)⟩
  have hY : HasCompactSupport (fun x => (Y x : E)) := by
    apply hηc.mono
    intro x hx
    contrapose! hx
    have hzero := Function.notMem_support.mp hx
    apply Function.notMem_support.mpr
    change η x • chartBasisVecFiber (I := I) α i x = 0
    rw [hzero, zero_smul]
  have hlocal := chartPushedRaw_memLp
    (pairing_memLp_of_hasCompactSupport hG hGn Y hY) α hO hOc hOs
  apply MemLp.ae_eq (hf_Lp := hlocal)
  filter_upwards [ae_restrict_mem hO] with z hz
  have hzt := hOs (subset_closure hz)
  have hzK : (extChartAt I α).symm ((toEuclidean (E := E)).symm z) ∈ K :=
    ⟨_, ⟨z, subset_closure hz, rfl⟩, rfl⟩
  have hηz : η ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) = 1 :=
    subset_of_mem_nhdsSet hηone hzK
  rw [Chart.chartPushedRaw_apply_of_mem α _ hzt,
    Chart.chartPushedRaw_apply_of_mem α _ hzt]
  change g.inner _ (G _) (η _ • chartBasisVecFiber (I := I) α i _) = _
  rw [hηz, one_smul]

omit [IsManifold I ∞ M] [SigmaCompactSpace M] in
private lemma chartPullback_compact_support
    (α : M) {ψ : Eucl → ℝ} (hψ : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ Chart.chartTargetEuclid (I := I) α) :
    HasCompactSupport (Chart.chartPullback I α ψ) ∧
      tsupport (Chart.chartPullback I α ψ) ⊆ (chartAt H α).source := by
  have htarget : (toEuclidean (E := E)).symm '' tsupport ψ ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hsupp hz
    rw [← hwz, ContinuousLinearEquiv.symm_apply_apply]
    exact hw
  let K := (extChartAt I α).symm '' ((toEuclidean (E := E)).symm '' tsupport ψ)
  have hK : IsCompact K :=
    (hψ.image (toEuclidean (E := E)).symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) α).mono htarget)
  have hKsource : K ⊆ (chartAt H α).source := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [extChartAt_source_eq_chartAt_source] using
      (extChartAt I α).map_target (htarget hy)
  have hs := Chart.tsupport_chartPullback_subset α hψ hsupp
  exact ⟨hK.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hKsource⟩

omit [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma scalarOnE_chartPullback
    (α : M) (ψ : Eucl → ℝ) {y : E} (hy : y ∈ (extChartAt I α).target) :
    scalarOnE (I := I) α (Chart.chartPullback I α ψ) y = ψ (toEuclidean y) := by
  have hyM : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target hy
  rw [scalarOnE, Chart.chartPullback_apply_of_mem α ψ hyM, (extChartAt I α).right_inv hy]

omit [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma partialDeriv_scalarOnE_chartPullback [I.Boundaryless]
    (α : M) {ψ : Eucl → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin (Module.finrank ℝ E)) {y : E} (hy : y ∈ (extChartAt I α).target) :
    partialDeriv i (scalarOnE (I := I) α (Chart.chartPullback I α ψ)) y =
      fderiv ℝ ψ (toEuclidean y) (EuclideanSpace.single i 1) := by
  have heq : scalarOnE (I := I) α (Chart.chartPullback I α ψ) =ᶠ[𝓝 y]
      (fun z => ψ (toEuclidean z)) := by
    filter_upwards [(isOpen_extChartAt_target (I := I) α).mem_nhds hy] with z hz
    exact scalarOnE_chartPullback α ψ hz
  have hd := (hψ.differentiable (by simp) (toEuclidean y)).hasFDerivAt.comp y
    (toEuclidean (E := E)).hasFDerivAt
  rw [partialDeriv, heq.fderiv_eq]
  change fderiv ℝ (ψ ∘ toEuclidean (E := E)) y (chartModelBasis E i) = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    chartModelBasis_apply, ContinuousLinearEquiv.apply_symm_apply]


private lemma hasWeakPartialDeriv_chartPushedRaw_of_metricL2 [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (α : M) (i : Fin (Module.finrank ℝ E)) :
    DeGiorgi.HasWeakPartialDeriv i
      (Chart.chartPushedRaw I α (fun x => g.inner x (G x) (chartBasisVecFiber (I := I) α i x)))
      (Chart.chartPushedRaw I α u) (Chart.chartTargetEuclid (I := I) α) := by
  intro ψ hψ hψc hψs
  have hφ := Chart.chartPullback_contMDiff α hψ hψc hψs
  obtain ⟨hφc, hφs⟩ := chartPullback_compact_support α hψc hψs
  have hpair := chart_pairing_of_compact_support hG hu hGn α i hφ hφc hφs
  have hmeas : MeasurableEmbedding (toEuclidean (E := E)) :=
    (toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpres : MeasurePreserving (toEuclidean (E := E)) (modelHaar (E := E)) volume :=
    ⟨hmeas.measurable, map_toEuclidean_modelHaar_eq_volume⟩
  have htransport (F : Eucl → ℝ) :
      (∫ z in Chart.chartTargetEuclid (I := I) α, F z) =
        ∫ y in (extChartAt I α).target, F (toEuclidean y) ∂modelHaar (E := E) :=
    hpres.setIntegral_image_emb hmeas F (extChartAt I α).target
  rw [htransport, htransport]
  have hleft_eq : (∫ y in (extChartAt I α).target,
      Chart.chartPushedRaw I α u (toEuclidean y) *
        fderiv ℝ ψ (toEuclidean y) (EuclideanSpace.single i 1) ∂modelHaar (E := E)) =
      ∫ y in (extChartAt I α).target, scalarOnE (I := I) α u y *
        partialDeriv i (scalarOnE (I := I) α (Chart.chartPullback I α ψ)) y
        ∂modelHaar (E := E) := by
    apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
    intro y hy
    have hyE : toEuclidean y ∈ Chart.chartTargetEuclid (I := I) α := ⟨y, hy, rfl⟩
    dsimp only
    rw [Chart.chartPushedRaw_apply_of_mem α u hyE,
      ContinuousLinearEquiv.symm_apply_apply, partialDeriv_scalarOnE_chartPullback α hψ i hy]
    rfl
  have hright_eq : (∫ y in (extChartAt I α).target,
      Chart.chartPushedRaw I α (fun x => g.inner x (G x) (chartBasisVecFiber (I := I) α i x))
        (toEuclidean y) * ψ (toEuclidean y) ∂modelHaar (E := E)) =
      ∫ y in (extChartAt I α).target,
        g.inner ((extChartAt I α).symm y) (G ((extChartAt I α).symm y))
          (chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y)) *
            scalarOnE (I := I) α (Chart.chartPullback I α ψ) y ∂modelHaar (E := E) := by
    apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
    intro y hy
    have hyE : toEuclidean y ∈ Chart.chartTargetEuclid (I := I) α := ⟨y, hy, rfl⟩
    dsimp only
    rw [Chart.chartPushedRaw_apply_of_mem α _ hyE, ContinuousLinearEquiv.symm_apply_apply,
      scalarOnE_chartPullback α ψ hy]
  rw [hleft_eq, hright_eq]
  linarith only [hpair]


/-- On a relatively compact open chart domain, the scalar and the canonical covariant
components of an intrinsic weak gradient are in Euclidean `L²`, and those components
are the weak partial derivatives. No compactness of the ambient manifold or boundary
condition on the chart domain is required. -/
theorem HasWeakRiemannianGradLp.chart_weakPartials_on_precompact [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    MemLp (Chart.chartPushedRaw I α u) 2 (volume.restrict O) ∧
      ∀ i : Fin (Module.finrank ℝ E),
        MemLp (Chart.chartPushedRaw I α
          (fun x => g.inner x (G x) (chartBasisVecFiber (I := I) α i x))) 2
          (volume.restrict O) ∧
        DeGiorgi.HasWeakPartialDeriv i
          (Chart.chartPushedRaw I α
            (fun x => g.inner x (G x) (chartBasisVecFiber (I := I) α i x)))
          (Chart.chartPushedRaw I α u) O := by
  refine ⟨chartPushedRaw_memLp hu α hO.measurableSet hOc hOs, fun i => ⟨?_, ?_⟩⟩
  · exact chartComponent_memLp hG hGn α i hO.measurableSet hOc hOs
  · exact (hasWeakPartialDeriv_chartPushedRaw_of_metricL2 hG hu hGn α i).restrict hO
      (subset_closure.trans hOs)

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
