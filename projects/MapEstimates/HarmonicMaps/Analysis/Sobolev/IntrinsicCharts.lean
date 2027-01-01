/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.WeakChartTest
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Integrability
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.WeakChartDerivative
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import DifferentialGeometry.Topology.Manifold.CompactCutoff
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses

/-!
# Intrinsic weak gradients in local coordinate charts

Compact chart tests derive the actual Euclidean weak derivative from the
original intrinsic gradient and Riemannian volume. Global intrinsic W1p data
give a retained coordinate witness on a relatively compact open chart domain.
Neither ambient compactness nor completeness is required. The membership
bounds may depend on the compact chart region.

The reservation applies only to original additions. Adapted DifferentialGeometry
material remains under Apache License 2.0. See
LICENSES/DifferentialGeometry-Apache-2.0.txt and
LICENSES/DifferentialGeometry-NOTICE.txt. No upstream source is relicensed.
The chart derivative also adapts Intrinsic/WeakChartDerivative.lean:57-138;
the compact pairing bound adapts Intrinsic/WeakProduct.lean:68-87, at the same
pinned revision and under the same Apache-2.0 notices.

The final chart-density cancellation adapts Intrinsic/WeakChartTest.lean,
lines 143-223, DifferentialGeometry revision
10ddf1ae376ca4679fbeca5631e37de9f1a32342. The modifications replace global
compactness and global L1 bounds by compact test support and local L1 bounds,
using the existing local metric-volume and chart-integrability theorems.

Source: Chapter3 V147, l:energy:intrinsic_chart_sobolev and
e:energy:intrinsic_chart_gradient. This is not a stationarity assertion.
-/

section
set_option autoImplicit false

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
variable [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compact smooth test pairs integrably with a locally integrable rough
intrinsic gradient. Compactness is required only of the actual test support. -/
theorem HasWeakRiemannianGradLp.pairing_integrable_of_hasCompactSupport
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : LocallyIntegrable (fun x => Real.sqrt (g.inner x (G x) (G x)))
      (riemannianVolumeMeasure I M g))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x : M => (X x : E))) :
    Integrable (fun x => g.inner x (G x) (X x))
      (riemannianVolumeMeasure I M g) := by
  have hnorm : Continuous (fun x => Real.sqrt (g.inner x (X x) (X x))) :=
    Real.continuous_sqrt.comp
      (TangentBundle.continuous_g_inner_of_smooth_sections g X X)
  have hnormc : HasCompactSupport (fun x => Real.sqrt (g.inner x (X x) (X x))) := by
    apply HasCompactSupport.of_support_subset_isCompact hX
    intro x hx
    by_contra hxX
    have hzero : X x = 0 := image_eq_zero_of_notMem_tsupport hxX
    exact hx (by simp only [hzero, map_zero, Real.sqrt_zero])
  have hdom : Integrable (fun x => Real.sqrt (g.inner x (G x) (G x)) *
      Real.sqrt (g.inner x (X x) (X x))) (riemannianVolumeMeasure I M g) := by
    simpa only [smul_eq_mul, mul_comm] using
      hGn.integrable_smul_left_of_hasCompactSupport hnorm hnormc
  refine hdom.mono' (hG.pairing_aestronglyMeasurable X) ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact EquivalenceReverse.abs_g_inner_le_sqrt_mul_sqrt g x (G x) (X x)

/-- The existing rough intrinsic weak gradient gives the ordinary chart weak
pairing against every compactly supported smooth chart test. The source may be
an open manifold, with neither ambient compactness nor completeness. -/
theorem HasWeakRiemannianGradLp.chart_pairing_of_hasCompactSupport [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : (x : M) → TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : LocallyIntegrable u (riemannianVolumeMeasure I M g))
    (hGn : LocallyIntegrable (fun x => Real.sqrt (g.inner x (G x) (G x)))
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
  let X := weightedChartTest g α i φ hφ hsupp
  have hXs : tsupport X ⊆ tsupport φ :=
    tsupport_weightedChartTest_subset g α i φ hφ hsupp
  have hXc : HasCompactSupport (fun x : M => (X x : E)) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) hXs
  have hleft := hG.pairing_integrable_of_hasCompactSupport hGn X hXc
  have hright : Integrable (fun x => u x * divergenceG g X x)
      (riemannianVolumeMeasure I M g) := by
    simpa only [smul_eq_mul] using
      hu.integrable_smul_right_of_hasCompactSupport
        (divergence_g_contMDiff g X).continuous (hasCompactSupport_divergence_g g hXc)
  have hlefts : tsupport (fun x => g.inner x (G x) (X x)) ⊆ tsupport X := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hxX
    have hzero : X x = 0 := image_eq_zero_of_notMem_tsupport hxX
    exact hx (by
      change g.inner x (G x) (X x) = 0
      rw [hzero, map_zero])
  have hrights : tsupport (fun x => u x * divergenceG g X x) ⊆ tsupport X := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    apply support_divergence_g_subset g X
    intro hzero
    exact hx (by
      change u x * divergenceG g X x = 0
      rw [hzero, mul_zero])
  have hleftc : HasCompactSupport (fun x => g.inner x (G x) (X x)) :=
    hXc.of_isClosed_subset (isClosed_tsupport _) hlefts
  have hrightc : HasCompactSupport (fun x => u x * divergenceG g X x) :=
    hXc.of_isClosed_subset (isClosed_tsupport _) hrights
  have hleftsource := hlefts.trans (hXs.trans hsupp)
  have hrightsource := hrights.trans (hXs.trans hsupp)
  have hleftchart : Integrable (fun x => g.inner x (G x) (X x))
      (chartLocalMeasure g α) :=
    (integrable_riemannianVolumeMeasure_iff_chartLocalMeasure_of_tsupport_subset
      g α hleftc (by simpa only [extChartAt_source] using hleftsource)).mp hleft
  have hrightchart : Integrable (fun x => u x * divergenceG g X x)
      (chartLocalMeasure g α) :=
    (integrable_riemannianVolumeMeasure_iff_chartLocalMeasure_of_tsupport_subset
      g α hrightc (by simpa only [extChartAt_source] using hrightsource)).mp hright
  have hweak := hG.pairing_eq X hXc
  rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
      g α hleftc hleftsource hleftchart.aestronglyMeasurable,
    integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
      g α hrightc hrightsource hrightchart.aestronglyMeasurable] at hweak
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
    have hyB : (extChartAt I α).symm y ∈
        (trivializationAt E (TangentSpace I) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hyM
    dsimp only
    rw [show divergenceG g X ((extChartAt I α).symm y) = _ from
      divergence_weightedChartTest g α i φ hφ hsupp hyM,
      (extChartAt I α).right_inv hy]
    dsimp only [chartDensityOnE, scalarOnE]
    rw [mul_left_comm, mul_div_cancel₀ _ (chartDensity_pos g α hyB).ne']
  dsimp only [chartDensityOnE] at hleft_eq hright_eq
  rw [hleft_eq, hright_eq] at hweak
  exact hweak

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end


section
set_option autoImplicit false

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
variable [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [IsManifold I ∞ M] [SigmaCompactSpace M] in
private lemma chartPullback_compact_source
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
  have hsK : tsupport (Chart.chartPullback I α ψ) ⊆ K :=
    Chart.tsupport_chartPullback_subset α hψ hsupp
  exact ⟨hK.of_isClosed_subset (isClosed_tsupport _) hsK, hsK.trans hKsource⟩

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


theorem HasWeakRiemannianGradLp.hasWeakPartialDeriv_chartPushedRaw_of_locallyIntegrable
    [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : LocallyIntegrable u (riemannianVolumeMeasure I M g))
    (hGn : LocallyIntegrable (fun x => Real.sqrt (g.inner x (G x) (G x)))
      (riemannianVolumeMeasure I M g))
    (α : M) (i : Fin (Module.finrank ℝ E)) :
    DeGiorgi.HasWeakPartialDeriv i
      (Chart.chartPushedRaw I α (fun x => g.inner x (G x) (chartBasisVecFiber (I := I) α i x)))
      (Chart.chartPushedRaw I α u) (Chart.chartTargetEuclid (I := I) α) := by
  intro ψ hψ hψc hψs
  have hφ := Chart.chartPullback_contMDiff α hψ hψc hψs
  obtain ⟨hφc, hφs⟩ := chartPullback_compact_source α hψc hψs
  have hpair := hG.chart_pairing_of_hasCompactSupport hu hGn α i hφ hφc hφs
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

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end


section
set_option autoImplicit false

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
variable [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private theorem memLp_comp_chartInverse
    {g : SmoothRiemannianMetric I M} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : M → ℝ} (hf : MemLp f p (riemannianVolumeMeasure I M g))
    (α : M) {V : Set Eucl} (hV : MeasurableSet V) (hVc : IsCompact (closure V))
    (hVs : closure V ⊆ Chart.chartTargetEuclid (I := I) α) :
    MemLp (fun z => f ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))) p
      (volume.restrict V) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let U := chartRestrictionLp g α hV hVc hVs p (hf.toLp f)
  have hU : MemLp (U : Eucl → ℝ) p (volume.restrict V) := Lp.memLp U
  apply hU.ae_eq
  exact (chartRestrictionLp_coeFn g α hV hVc hVs p (hf.toLp f)).trans
    (ae_chartInverse_of_ae g α hV hVc hVs hf.coeFn_toLp)

/-- Compact smooth vector tests pair in the same Lp space with the original
intrinsic weak gradient, without ambient compactness. -/
theorem HasWeakRiemannianGradLp.pairing_memLp_of_hasCompactSupport
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : (x : M) → TangentSpace I x} {p : ℝ≥0∞}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) p
      (riemannianVolumeMeasure I M g))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : HasCompactSupport X) :
    MemLp (fun x => g.inner x (G x) (X x)) p (riemannianVolumeMeasure I M g) := by
  have hnorm : Continuous (fun x => Real.sqrt (g.inner x (X x) (X x))) :=
    Real.continuous_sqrt.comp (TangentBundle.continuous_g_inner_of_smooth_sections g X X)
  have hnormc : HasCompactSupport (fun x => Real.sqrt (g.inner x (X x) (X x))) := by
    apply HasCompactSupport.of_support_subset_isCompact hX
    intro x hx
    by_contra hxX
    have hzero : X x = 0 := image_eq_zero_of_notMem_tsupport hxX
    exact hx (by simp only [hzero, map_zero, Real.sqrt_zero])
  have hdom : MemLp (fun x => Real.sqrt (g.inner x (X x) (X x)) *
      Real.sqrt (g.inner x (G x) (G x))) p (riemannianVolumeMeasure I M g) :=
    (hnorm.memLp_top_of_hasCompactSupport hnormc (riemannianVolumeMeasure I M g)).fun_mul hGn
  refine hdom.mono (hG.pairing_aestronglyMeasurable X) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  simpa only [mul_comm] using
    EquivalenceReverse.abs_g_inner_le_sqrt_mul_sqrt g x (G x) (X x)

private theorem memLp_chart_gradient_component
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E} {p : ℝ≥0∞}
    (hG : HasWeakRiemannianGradLp g u G) (hp : 1 ≤ p)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) p
      (riemannianVolumeMeasure I M g))
    (α : M) {V : Set Eucl} (hV : MeasurableSet V) (hVc : IsCompact (closure V))
    (hVs : closure V ⊆ Chart.chartTargetEuclid (I := I) α)
    (i : Fin (Module.finrank ℝ E)) :
    MemLp (fun z => g.inner ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))
      (G ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)))
      (chartBasisVecFiber (I := I) α i
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)))) p (volume.restrict V) := by
  let D : Set E := (toEuclidean (E := E)).symm '' closure V
  let K : Set M := (extChartAt I α).symm '' D
  have hD : IsCompact D := hVc.image (toEuclidean (E := E)).symm.continuous
  have hDs : D ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hVs hz
    rw [← hwz, ContinuousLinearEquiv.symm_apply_apply]
    exact hw
  have hK : IsCompact K := hD.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) α).mono hDs)
  have hKs : K ⊆ (chartAt H α).source := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [extChartAt_source] using (extChartAt I α).map_target (hDs hy)
  obtain ⟨β, hβ, hβc, hβs, _hβrange, hβone⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
      (I := I) hK (chartAt H α).open_source hKs
  let T := trivializationAt E (TangentSpace I) α
  have hβT : tsupport β ⊆ T.baseSet := by
    simpa only [T, TangentBundle.trivializationAt_baseSet] using hβs
  let X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun x => β x • chartBasisVecFiber (I := I) α i x,
      hβ.contMDiffOn.smul_section_of_tsupport T.open_baseSet hβT
        (chartBasisVec_contMDiffOn α i)⟩
  have hXc : HasCompactSupport X :=
    hβc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left β _)
  have hm := memLp_comp_chartInverse hp (hG.pairing_memLp_of_hasCompactSupport hGn X hXc)
    α hV hVc hVs
  apply hm.ae_eq
  filter_upwards [ae_restrict_mem hV] with z hz
  have hzK : (extChartAt I α).symm ((toEuclidean (E := E)).symm z) ∈ K :=
    ⟨_, ⟨z, subset_closure hz, rfl⟩, rfl⟩
  have hβz : β ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) = 1 :=
    hβone.self_of_nhdsSet hzK
  change g.inner _ _ (β _ • chartBasisVecFiber (I := I) α i _) = _
  rw [hβz, one_smul]

/-- The actual intrinsic weak-gradient field gives an actual Euclidean Sobolev
witness on every relatively compact open chart subdomain. -/
def HasWeakRiemannianGradLp.chartMemW1pWitness [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E} {p : ℝ≥0∞}
    (hG : HasWeakRiemannianGradLp g u G) (hp : 1 ≤ p)
    (hu : MemLp u p (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) p
      (riemannianVolumeMeasure I M g))
    (α : M) {V : Set Eucl} (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVs : closure V ⊆ Chart.chartTargetEuclid (I := I) α) :
    DeGiorgi.MemW1pWitness p
      (fun z => u ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))) V := by
  have : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  refine { memLp := memLp_comp_chartInverse hp hu α hV.measurableSet hVc hVs
           weakGrad := fun z => WithLp.toLp 2 (fun i =>
             g.inner ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))
               (G ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)))
               (chartBasisVecFiber (I := I) α i
                 ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))))
           weakGrad_component_memLp := fun i =>
             memLp_chart_gradient_component hG hp hGn α hV.measurableSet hVc hVs i
           isWeakGrad := ?_ }
  intro i
  have hweak := hG.hasWeakPartialDeriv_chartPushedRaw_of_locallyIntegrable
    (hu.locallyIntegrable hp) (hGn.locallyIntegrable hp) α i
  have hlocal := DeGiorgi.HasWeakPartialDeriv.restrict hV
    (subset_closure.trans hVs) hweak
  apply hlocal.congr_ae
  · filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact Chart.chartPushedRaw_apply_of_mem α u ((subset_closure.trans hVs) hz)
  · filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact Chart.chartPushedRaw_apply_of_mem α _ ((subset_closure.trans hVs) hz)

/-- The displayed coordinate gradient is the covector of the same original
intrinsic weak gradient, pointwise in the actual selected representative. -/
theorem HasWeakRiemannianGradLp.chartMemW1pWitness_weakGrad [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E} {p : ℝ≥0∞}
    (hG : HasWeakRiemannianGradLp g u G) (hp : 1 ≤ p)
    (hu : MemLp u p (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) p
      (riemannianVolumeMeasure I M g))
    (α : M) {V : Set Eucl} (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVs : closure V ⊆ Chart.chartTargetEuclid (I := I) α) (z : Eucl)
    (i : Fin (Module.finrank ℝ E)) :
    (hG.chartMemW1pWitness hp hu hGn α hV hVc hVs).weakGrad z i =
      g.inner ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))
        (G ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)))
        (chartBasisVecFiber (I := I) α i
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))) := rfl

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end
