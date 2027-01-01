/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.LocalChartTransport
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-!
# Local chart energy comparison

Compare the actual metric errors of compact smooth chart pullbacks with the native
Euclidean first-order Sobolev error on a fixed relatively compact chart domain.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal Matrix

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma inner_self_eq_inverse_gram
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (v : TangentSpace I x) :
    g.inner x v v = ∑ i, ∑ j, chartInvGramMatrix g α x i j *
      g.inner x v (chartBasisVecFiber (I := I) α j x) *
      g.inner x v (chartBasisVecFiber (I := I) α i x) := by
  classical
  have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := hx
  let b := chartBasisFamily (I := I) α hbase
  let c : Fin (Module.finrank ℝ E) → ℝ := fun i => b.repr v i
  let q : Fin (Module.finrank ℝ E) → ℝ :=
    fun i => g.inner x v (chartBasisVecFiber (I := I) α i x)
  have hv : ∑ i, c i • chartBasisVecFiber (I := I) α i x = v := by
    simpa only [c, ← chartBasisFamily_apply (I := I) α hbase] using b.sum_repr v
  have hq : q = chartGramMatrix g α x *ᵥ c := by
    funext i
    calc
      q i = g.inner x (chartBasisVecFiber (I := I) α i x) v := g.symm x _ _
      _ = g.inner x (chartBasisVecFiber (I := I) α i x)
          (∑ j, c j • chartBasisVecFiber (I := I) α j x) := congrArg _ hv.symm
      _ = (chartGramMatrix g α x *ᵥ c) i := by
        simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct,
          chartGramMatrix_apply]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hc : c = chartInvGramMatrix g α x *ᵥ q := by
    rw [hq, Matrix.mulVec_mulVec, chartInvGramMatrix_mul_chartGramMatrix g α hbase,
      Matrix.one_mulVec]
  calc
    g.inner x v v = g.inner x (∑ i, c i • chartBasisVecFiber (I := I) α i x) v :=
      congrArg (fun w => g.inner x w v) hv.symm
    _ = ∑ i, c i * q i := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [g.symm x (chartBasisVecFiber (I := I) α i x) v]
    _ = _ := by
      rw [hc]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, q]

private lemma metricNorm_le_inverse_gram
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (v : TangentSpace I x)
    {B : ℝ} (hB : 0 ≤ B) (hb : chartInvGramMatrixL1Sum g α x ≤ B) :
    Real.sqrt (g.inner x v v) ≤ Real.sqrt B *
      ∑ i, |g.inner x v (chartBasisVecFiber (I := I) α i x)| := by
  classical
  let q : Fin (Module.finrank ℝ E) → ℝ :=
    fun i => g.inner x v (chartBasisVecFiber (I := I) α i x)
  let S : ℝ := ∑ i, |q i|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hq (i) : |q i| ≤ S :=
    Finset.single_le_sum (f := fun j => |q j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hp (i j) : |q j * q i| ≤ S ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (hq j) (hq i) (abs_nonneg _) hS
  have hs : g.inner x v v ≤ B * S ^ 2 := by
    rw [inner_self_eq_inverse_gram g α hx v]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (sq_nonneg S))
    change (∑ i, ∑ j, chartInvGramMatrix g α x i j * q j * q i) ≤
      chartInvGramMatrixL1Sum g α x * S ^ 2
    unfold chartInvGramMatrixL1Sum
    rw [Finset.sum_mul, Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    calc
      _ ≤ |chartInvGramMatrix g α x i j * q j * q i| := le_abs_self _
      _ = |chartInvGramMatrix g α x i j| * |q j * q i| := by
        rw [mul_assoc, abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp i j) (abs_nonneg _)
  have h := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul hB, Real.sqrt_sq hS] at h
  exact h

variable [T2Space M] [SigmaCompactSpace M]

private lemma volume_restrict_chart_domain
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    (riemannianVolumeMeasure I M g).restrict
        ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) =
      (((modelHaar (E := E)).restrict ((toEuclidean (E := E)) ⁻¹' O)).withDensity
        (fun y => ENNReal.ofReal (chartDensityOnE g α y))).map (extChartAt I α).symm := by
  let e := toEuclidean (E := E)
  let A : Set E := e ⁻¹' O
  let W := (chartAt H α).source ∩ (extChartAt I α) ⁻¹' A
  let K := (extChartAt I α).symm '' (e.symm '' closure O)
  have hAs : A ⊆ (extChartAt I α).target := by
    intro y hy
    obtain ⟨y', hy', he⟩ := hOs (subset_closure hy)
    exact e.injective he ▸ hy'
  have hDs : e.symm '' closure O ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hOs hz
    simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hy
  have hK : IsCompact K :=
    (hOc.image e.symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) α).mono hDs)
  have hKs : K ⊆ (chartAt H α).source := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target (hDs hy)
  have hW : IsOpen W := by
    have hc : ContinuousOn (extChartAt I α) (chartAt H α).source := by
      simpa only [extChartAt_source_eq_chartAt_source] using continuousOn_extChartAt (I := I) α
    exact hc.isOpen_inter_preimage (chartAt H α).open_source (hO.preimage e.continuous)
  have hWK : W ⊆ K := by
    rintro x ⟨hx, hxo⟩
    refine ⟨extChartAt I α x, ⟨e (extChartAt I α x), subset_closure hxo, ?_⟩, ?_⟩
    · exact e.symm_apply_apply _
    · exact (extChartAt I α).left_inv (by simpa only [extChartAt_source_eq_chartAt_source] using hx)
  have hvol : (riemannianVolumeMeasure I M g).restrict W =
      (chartLocalMeasure g α).restrict W := by
    rw [← Measure.restrict_restrict_of_subset hWK,
      riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g α hK hKs,
      Measure.restrict_restrict_of_subset hWK]
  have hm : AEMeasurable (extChartAt I α).symm
      (((modelHaar (E := E)).restrict (extChartAt I α).target).withDensity
        (fun y => ENNReal.ofReal (chartDensityOnE g α y))) :=
    (aemeasurable_extChartAt_symm_restrict_target (I := I) α).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hset : (extChartAt I α).symm ⁻¹' W ∩ (extChartAt I α).target = A := by
    ext y
    constructor
    · rintro ⟨hy, hyt⟩
      change (extChartAt I α).symm y ∈ (chartAt H α).source ∧
        extChartAt I α ((extChartAt I α).symm y) ∈ A at hy
      simpa only [(extChartAt I α).right_inv hyt] using hy.2
    · intro hy
      have hyt := hAs hy
      refine ⟨⟨?_, ?_⟩, hyt⟩
      · simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target hyt
      · change extChartAt I α ((extChartAt I α).symm y) ∈ A
        rwa [(extChartAt I α).right_inv hyt]
  change (riemannianVolumeMeasure I M g).restrict W = _
  rw [hvol, chartLocalMeasure_def]
  change (Measure.map (extChartAt I α).symm
    (((modelHaar (E := E)).restrict (extChartAt I α).target).withDensity
      (fun y => ENNReal.ofReal (chartDensityOnE g α y)))).restrict W = _
  rw [Measure.restrict_map_of_aemeasurable hm hW.measurableSet,
    restrict_withDensity', Measure.restrict_restrict'
      (measurableSet_extChartAt_target (I := I) α), hset]

private lemma raw_chart_memLp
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

private lemma exists_scalar_chart_bound
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : M → ℝ),
      MemLp f 2 (riemannianVolumeMeasure I M g) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M g,
        x ∉ ((chartAt H α).source ∩
          (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) → f x = 0) →
      eLpNorm f 2 (riemannianVolumeMeasure I M g) ≤ ENNReal.ofReal C *
        eLpNorm (Chart.chartPushedRaw I α f) 2 (volume.restrict O) := by
  classical
  let e := toEuclidean (E := E)
  let A : Set E := e ⁻¹' O
  let W := (chartAt H α).source ∩ (extChartAt I α) ⁻¹' A
  let D := e.symm '' closure O
  have hD : IsCompact D := hOc.image e.symm.continuous
  have hDs : D ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hOs hz
    simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hy
  have hAs : A ⊆ (extChartAt I α).target := by
    intro y hy
    obtain ⟨y', hy', he⟩ := hOs (subset_closure hy)
    exact e.injective he ▸ hy'
  have hA : MeasurableSet A := (hO.preimage e.continuous).measurableSet
  have hW : MeasurableSet W := by
    have hc : ContinuousOn (extChartAt I α) (chartAt H α).source := by
      simpa only [extChartAt_source_eq_chartAt_source] using continuousOn_extChartAt (I := I) α
    exact (hc.isOpen_inter_preimage (chartAt H α).open_source
      (hO.preimage e.continuous)).measurableSet
  obtain ⟨B, hB⟩ := hD.bddAbove_image
    ((chartDensityOnE_contDiffOn g α).continuousOn.mono hDs)
  let L : ℝ := max B 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right B 1)
  let C : ℝ := max 1 (L ^ (1 / 2 : ℝ))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro f hf hfzero
  let ν := ((modelHaar (E := E)).restrict A).withDensity
    (fun y => ENNReal.ofReal (chartDensityOnE g α y))
  have hvol : (riemannianVolumeMeasure I M g).restrict W =
      ν.map (extChartAt I α).symm := volume_restrict_chart_domain g α hO hOc hOs
  have hinv : AEMeasurable (extChartAt I α).symm ν :=
    ((aemeasurable_extChartAt_symm_restrict_target (I := I) α).mono_measure
      (Measure.restrict_mono hAs le_rfl)).mono_ac (withDensity_absolutelyContinuous _ _)
  have hmap : AEStronglyMeasurable f (ν.map (extChartAt I α).symm) := by
    rw [← hvol]
    exact hf.aestronglyMeasurable.restrict
  have heq : W.indicator f =ᵐ[riemannianVolumeMeasure I M g] f := by
    filter_upwards [hfzero] with x hx
    by_cases hw : x ∈ W
    · exact Set.indicator_of_mem hw f
    · rw [Set.indicator_of_notMem hw, hx hw]
  have hν : ν ≤ ENNReal.ofReal L • (modelHaar (E := E)).restrict A := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hA] with y hy
    apply ENNReal.ofReal_le_ofReal
    exact (hB ⟨y, ⟨e y, subset_closure hy, e.symm_apply_apply y⟩, rfl⟩).trans
      (le_max_left B 1)
  have hraw := raw_chart_memLp hf α hO.measurableSet hOc hOs
  have hcoord : eLpNorm (f ∘ (extChartAt I α).symm) 2
      ((modelHaar (E := E)).restrict A) =
      eLpNorm (Chart.chartPushedRaw I α f) 2 (volume.restrict O) := by
    have heqf : f ∘ (extChartAt I α).symm =ᵐ[(modelHaar (E := E)).restrict A]
        (Chart.chartPushedRaw I α f) ∘ e := by
      filter_upwards [ae_restrict_mem hA] with y hy
      simp only [Function.comp_apply, Chart.chartPushedRaw_apply_of_mem α f
        (hOs (subset_closure hy)), e, ContinuousLinearEquiv.symm_apply_apply]
    rw [eLpNorm_congr_ae heqf]
    exact eLpNorm_comp_measurePreserving hraw.aestronglyMeasurable
      ((show MeasurePreserving e (modelHaar (E := E)) volume from
        ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume⟩).restrict_preimage
          hO.measurableSet)
  calc
    eLpNorm f 2 (riemannianVolumeMeasure I M g) =
        eLpNorm f 2 ((riemannianVolumeMeasure I M g).restrict W) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hW, eLpNorm_congr_ae heq]
    _ = eLpNorm (f ∘ (extChartAt I α).symm) 2 ν := by
      rw [hvol, eLpNorm_map_measure hmap hinv]
    _ ≤ (ENNReal.ofReal L) ^ (1 / (2 : ℝ≥0∞)).toReal *
        eLpNorm (f ∘ (extChartAt I α).symm) 2 ((modelHaar (E := E)).restrict A) :=
      eLpNorm_le_of_measure_le_smul hν
    _ ≤ _ := by
      rw [hcoord]
      apply mul_le_mul_of_nonneg_right ?_ zero_le
      norm_num only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      rw [ENNReal.ofReal_rpow_of_pos hL]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

private lemma metric_error_memLp [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u v : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hvc : HasCompactSupport v) :
    MemLp (fun x => Real.sqrt (g.inner x (gradFun g v x - G x)
      (gradFun g v x - G x))) 2 (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let Z := gradG g ⟨v, hv⟩
  have hZself : Continuous (fun x => g.inner x (Z x) (Z x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g Z Z
  have hZc := hasCompactSupport_grad_g g ⟨v, hv⟩ hvc
  have hnormc : HasCompactSupport (fun x => Real.sqrt (g.inner x (Z x) (Z x))) := by
    refine hZc.mono ?_
    intro x hx hzero
    apply hx
    have hz : Z x = (0 : TangentSpace I x) := hzero
    simp only [hz, map_zero, Real.sqrt_zero]
  have hZn : MemLp (fun x => Real.sqrt (g.inner x (Z x) (Z x))) 2
      (riemannianVolumeMeasure I M g) :=
    (Real.continuous_sqrt.comp hZself).memLp_of_hasCompactSupport hnormc
  have hGself : AEStronglyMeasurable (fun x => g.inner x (G x) (G x))
      (riemannianVolumeMeasure I M g) := by
    refine (hGn.aestronglyMeasurable.pow 2).congr (Eventually.of_forall fun x => ?_)
    apply Real.sq_sqrt
    by_cases hx : G x = 0
    · simpa only [hx, map_zero] using (le_rfl : (0 : ℝ) ≤ 0)
    · exact (g.pos x (G x) hx).le
  have hself : AEStronglyMeasurable (fun x => g.inner x (Z x - G x) (Z x - G x))
      (riemannianVolumeMeasure I M g) := by
    refine ((hZself.aestronglyMeasurable.add hGself).sub
      ((hG.pairing_aestronglyMeasurable Z).const_mul 2)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, map_sub, sub_apply]
    rw [g.symm x (Z x) (G x)]
    ring
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hself
  apply (hZn.add hGn).mono hm
  filter_upwards with x
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have ht := Geometry.Riemannian.sqrt_inner_add_le g x (Z x) (-G x)
  simpa only [sub_eq_add_neg, map_neg, neg_apply, neg_neg] using ht

omit [SigmaCompactSpace M] in
private lemma pullback_properties
    (α : M) {O : Set Eucl} (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α)
    {ψ : Eucl → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ O) :
    ContMDiff I 𝓘(ℝ) ∞ (Chart.chartPullback I α ψ) ∧
      HasCompactSupport (Chart.chartPullback I α ψ) ∧
      tsupport (Chart.chartPullback I α ψ) ⊆
        (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O := by
  have hts := hψs.trans hOs
  have htarget : (toEuclidean (E := E)).symm '' tsupport ψ ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hts hz
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hw
  have hcompact : IsCompact ((extChartAt I α).symm ''
      ((toEuclidean (E := E)).symm '' tsupport ψ)) :=
    (hψc.image (toEuclidean (E := E)).symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) α).mono htarget)
  have hs := Chart.tsupport_chartPullback_subset α hψc hts
  refine ⟨Chart.chartPullback_contMDiff α hψ hψc hts,
    hcompact.of_isClosed_subset (isClosed_tsupport _) hs, ?_⟩
  intro x hx
  obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := hs hx
  have hyt := htarget ⟨z, hz, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target hyt
  · change toEuclidean (extChartAt I α ((extChartAt I α).symm
      ((toEuclidean (E := E)).symm z))) ∈ O
    simpa only [(extChartAt I α).right_inv hyt, ContinuousLinearEquiv.apply_symm_apply]
      using hψs hz

omit [T2Space M] [SigmaCompactSpace M] in
private lemma pullback_gradient_component [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M) {ψ : Eucl → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {x : M} (hx : x ∈ (chartAt H α).source)
    (hφ : MDifferentiableAt I 𝓘(ℝ) (Chart.chartPullback I α ψ) x)
    (i : Fin (Module.finrank ℝ E)) :
    g.inner x (gradFun g (Chart.chartPullback I α ψ) x)
      (chartBasisVecFiber (I := I) α i x) =
      fderiv ℝ ψ (toEuclidean (extChartAt I α x)) (EuclideanSpace.single i 1) := by
  have hxs : x ∈ (extChartAt I α).source := by
    simpa only [extChartAt_source_eq_chartAt_source] using hx
  have hyt := (extChartAt I α).map_source hxs
  rw [inner_gradFun, mfderiv_chartBasisVecFiber_of_mdifferentiableAt α hφ hx
    (extChartAt_target_subset_interior_of_boundaryless (I := I) α hyt)]
  have heq : scalarOnE (I := I) α (Chart.chartPullback I α ψ) =ᶠ[𝓝 (extChartAt I α x)]
      (fun y => ψ (toEuclidean y)) := by
    filter_upwards [(isOpen_extChartAt_target (I := I) α).mem_nhds hyt] with y hy
    have hyM : (extChartAt I α).symm y ∈ (chartAt H α).source := by
      simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target hy
    rw [scalarOnE, Chart.chartPullback_apply_of_mem α ψ hyM, (extChartAt I α).right_inv hy]
  have hd := (hψ.differentiable (by simp) (toEuclidean (extChartAt I α x))).hasFDerivAt.comp _
    (toEuclidean (E := E)).hasFDerivAt
  rw [partialDeriv, heq.fderiv_eq]
  change fderiv ℝ (ψ ∘ toEuclidean (E := E)) (extChartAt I α x) (chartModelBasis E i) = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    chartModelBasis_apply, ContinuousLinearEquiv.apply_symm_apply]

private lemma firstOrder_error_norm_eq
    {d : ℕ} {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    {f ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {β : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict O))
    (hβ : ∀ i, MemLp (β i) 2 (volume.restrict O) ∧
      DeGiorgi.HasWeakPartialDeriv i (β i) f O)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ O) :
    Euclidean.iteratedWeakSobolevNorm 1 2 (fun z => f z - ψ z) O =
      eLpNorm (fun z => f z - ψ z) 2 (volume.restrict O) +
        ∑ i, eLpNorm (fun z => β i z - fderiv ℝ ψ z (EuclideanSpace.single i 1))
          2 (volume.restrict O) := by
  classical
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hfW : DeGiorgi.MemW1p 2 f O := ⟨hf, fun i => ⟨β i, hβ i⟩⟩
  have hψW : DeGiorgi.MemW1p 2 ψ O := Euclidean.MemWkp.one_iff_memW1p.mp
    (Euclidean.MemWkp_of_smooth_compactSupport hO hψ hψc hψs hp 1)
  have hnegW : DeGiorgi.MemW1p 2 (fun z => -ψ z) O := by
    simpa only [neg_one_mul] using Euclidean.MemW1p.const_smul hp hψW (-1)
  have hparts (i : Fin d) :
      Euclidean.chosenWeakPartialOrZero 2 i (fun z => f z - ψ z) O =ᵐ[volume.restrict O]
        (fun z => β i z - fderiv ℝ ψ z (EuclideanSpace.single i 1)) := by
    have hfβ := DeGiorgi.HasWeakPartialDeriv.ae_eq hO
      (Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem hfW i) (hβ i).2
      ((Euclidean.chosenWeakPartialOrZero_memLp_of_mem hfW i).locallyIntegrable hp)
      ((hβ i).1.locallyIntegrable hp)
    have hψpart := Euclidean.chosenWeakPartial_smooth_ae_eq hp hO hψ hψW i
    have hneg := Euclidean.chosenWeakPartialOrZero_const_smul_ae hp hO hψW (-1) i
    simp only [neg_one_mul] at hneg
    have hadd := Euclidean.chosenWeakPartialOrZero_add_ae hp hO hfW hnegW i
    simp only [← sub_eq_add_neg] at hadd
    filter_upwards [hfβ, hψpart, hneg, hadd] with z hzβ hzψ hzn hza
    rw [hza, hzn, hzβ, hzψ, sub_eq_add_neg]
  rw [Euclidean.wkpNorm_succ_eq_eLpNorm_add_sum_partial 0]
  simp only [Euclidean.wkpNorm_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact eLpNorm_congr_ae (hparts i)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma exists_inverse_gram_bound
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ O,
      chartInvGramMatrixL1Sum g α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) ≤ B := by
  have htarget (z) (hz : z ∈ closure O) :
      (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target := by
    obtain ⟨y, hy, rfl⟩ := hOs hz
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy
  have hc : ContinuousOn (fun z => chartInvGramMatrixL1Sum g α
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))) (closure O) := by
    apply (chartInvGramMatrix_l1Sum_continuousOn g α).comp
      ((continuousOn_extChartAt_symm (I := I) α).comp
        (toEuclidean (E := E)).symm.continuous.continuousOn htarget)
    intro z hz
    simpa only [Function.comp_apply, extChartAt_source_eq_chartAt_source] using
      (extChartAt I α).map_target (htarget z hz)
  obtain ⟨B, hB⟩ := hOc.bddAbove_image hc
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro z hz
  exact (hB ⟨z, subset_closure hz, rfl⟩).trans (le_max_right _ _)

/-- On a fixed relatively compact chart domain, one constant controls both the
scalar and actual metric-gradient errors of every compact smooth chart pullback.
The constant is chosen before the weak pair and the smooth approximant. -/
theorem exists_chartPullback_metricL2_error_bound [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : M → ℝ) (G : ∀ x : M, TangentSpace I x),
      HasWeakRiemannianGradLp g u G →
      MemLp u 2 (riemannianVolumeMeasure I M g) →
      MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
        (riemannianVolumeMeasure I M g) →
      tsupport u ⊆ ((chartAt H α).source ∩
        (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M g,
        x ∉ ((chartAt H α).source ∩
          (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) → G x = 0) →
      ∀ (ψ : Eucl → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
        let v := Chart.chartPullback I α ψ
        let N := Euclidean.iteratedWeakSobolevNorm 1 2
          (fun z => Chart.chartPushedRaw I α u z - ψ z) O
        ContMDiff I 𝓘(ℝ) ∞ v ∧ HasCompactSupport v ∧
          tsupport v ⊆ ((chartAt H α).source ∩
            (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) ∧
          eLpNorm (fun x => v x - u x) 2 (riemannianVolumeMeasure I M g) ≤
            ENNReal.ofReal C * N ∧
          eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g v x - G x)
            (gradFun g v x - G x))) 2 (riemannianVolumeMeasure I M g) ≤
            ENNReal.ofReal C * N := by
  classical
  obtain ⟨Cs, hCs, hscalar⟩ := exists_scalar_chart_bound g α hO hOc hOs
  obtain ⟨B, hB, hgram⟩ := exists_inverse_gram_bound g α hOc hOs
  let C := Cs * max 1 (Real.sqrt B)
  have hCs0 : 0 ≤ Cs := zero_le_one.trans hCs
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hC : 1 ≤ C := by
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Cs * max 1 (Real.sqrt B) :=
        mul_le_mul hCs (le_max_left _ _) zero_le_one hCs0
  have hCsC : Cs ≤ C := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (le_max_left 1 (Real.sqrt B)) hCs0
  have hCBC : Cs * Real.sqrt B ≤ C :=
    mul_le_mul_of_nonneg_left (le_max_right 1 (Real.sqrt B)) hCs0
  refine ⟨C, hC, ?_⟩
  intro u G hG hu hGn hus hGs ψ hψ hψc hψs
  let μ := riemannianVolumeMeasure I M g
  let W := (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O
  let v := Chart.chartPullback I α ψ
  let f := Chart.chartPushedRaw I α u
  let β := fun i : Fin (Module.finrank ℝ E) => Chart.chartPushedRaw I α
    (fun x => g.inner x (G x) (chartBasisVecFiber (I := I) α i x))
  let F := fun i : Fin (Module.finrank ℝ E) =>
    fun z => β i z - fderiv ℝ ψ z (EuclideanSpace.single i 1)
  let N := Euclidean.iteratedWeakSobolevNorm 1 2 (fun z => f z - ψ z) O
  let err := fun x => Real.sqrt (g.inner x (gradFun g v x - G x) (gradFun g v x - G x))
  obtain ⟨hv, hvc, hvs⟩ := pullback_properties α (subset_closure.trans hOs) hψ hψc hψs
  obtain ⟨hf, hβ⟩ := hG.chart_weakPartials_on_precompact hu hGn α hO hOc hOs
  have hnorm : N = eLpNorm (fun z => f z - ψ z) 2 (volume.restrict O) +
      ∑ i, eLpNorm (F i) 2 (volume.restrict O) :=
    firstOrder_error_norm_eq hO hf hβ hψ hψc hψs
  have hscalarN : eLpNorm (fun z => f z - ψ z) 2 (volume.restrict O) ≤ N := by
    rw [hnorm]
    exact le_add_of_nonneg_right zero_le
  have hsumN : (∑ i, eLpNorm (F i) 2 (volume.restrict O)) ≤ N := by
    rw [hnorm]
    exact le_add_of_nonneg_left zero_le
  have hF (i) : MemLp (F i) 2 (volume.restrict O) := by
    have hd : MemLp (fun z => fderiv ℝ ψ z (EuclideanSpace.single i 1)) 2
        (volume.restrict O) :=
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hψc.fderiv_apply (𝕜 := ℝ) _)
    exact (hβ i).1.sub hd
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hvLp : MemLp v 2 μ := hv.continuous.memLp_of_hasCompactSupport hvc
  have herr : MemLp err 2 μ := metric_error_memLp hG hGn hv hvc
  have hscalarzero : ∀ᵐ x ∂μ, x ∉ W → v x - u x = 0 := by
    filter_upwards with x hx
    change Chart.chartPullback I α ψ x - u x = 0
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hvs hs)),
      image_eq_zero_of_notMem_tsupport (fun hs => hx (hus hs)), sub_self]
  have herrzero : ∀ᵐ x ∂μ, x ∉ W → err x = 0 := by
    filter_upwards [hGs] with x hx hxW
    have hz : gradFun g v x = 0 := by
      by_contra hne
      exact hxW (hvs (support_gradFun_subset g v hne))
    simp only [err, hz, hx hxW, sub_self, map_zero, Real.sqrt_zero]
  have htarget (z) (hz : z ∈ O) :
      (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target := by
    obtain ⟨y, hy, rfl⟩ := hOs (subset_closure hz)
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy
  have hinverse (z) (hz : z ∈ O) :
      (extChartAt I α).symm ((toEuclidean (E := E)).symm z) ∈ (chartAt H α).source := by
    simpa only [extChartAt_source_eq_chartAt_source] using
      (extChartAt I α).map_target (htarget z hz)
  have hcoordscalar :
      eLpNorm (Chart.chartPushedRaw I α (fun x => v x - u x)) 2 (volume.restrict O) =
        eLpNorm (fun z => f z - ψ z) 2 (volume.restrict O) := by
    have heq : Chart.chartPushedRaw I α (fun x => v x - u x) =ᵐ[volume.restrict O]
        (fun z => ψ z - f z) := by
      filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
      rw [Chart.chartPushedRaw_apply_of_mem α _ (hOs (subset_closure hz))]
      change Chart.chartPullback I α ψ _ - u _ = ψ z - Chart.chartPushedRaw I α u z
      rw [Chart.chartPullback_apply_of_mem α ψ (hinverse z hz),
        (extChartAt I α).right_inv (htarget z hz), ContinuousLinearEquiv.apply_symm_apply,
        Chart.chartPushedRaw_apply_of_mem α u (hOs (subset_closure hz))]
    rw [eLpNorm_congr_ae heq]
    exact eLpNorm_sub_comm ψ f 2 (volume.restrict O)
  have hcoordmetric : eLpNorm (Chart.chartPushedRaw I α err) 2 (volume.restrict O) ≤
      ENNReal.ofReal (Real.sqrt B) * ∑ i, eLpNorm (F i) 2 (volume.restrict O) := by
    have hpoint : ∀ z ∈ O, Chart.chartPushedRaw I α err z ≤
        Real.sqrt B * ∑ i, |F i z| := by
      intro z hz
      let x := (extChartAt I α).symm ((toEuclidean (E := E)).symm z)
      have hx : x ∈ (chartAt H α).source := hinverse z hz
      have hp (i) : g.inner x (gradFun g v x - G x) (chartBasisVecFiber (I := I) α i x) =
          fderiv ℝ ψ z (EuclideanSpace.single i 1) - β i z := by
        rw [map_sub, sub_apply, pullback_gradient_component g α hψ hx
          (hv.mdifferentiable (by simp) x)]
        change fderiv ℝ ψ (toEuclidean (extChartAt I α x)) _ - _ = _
        rw [show extChartAt I α x = (toEuclidean (E := E)).symm z from
          (extChartAt I α).right_inv (htarget z hz), ContinuousLinearEquiv.apply_symm_apply]
        rw [show β i z = g.inner x (G x) (chartBasisVecFiber (I := I) α i x) from
          Chart.chartPushedRaw_apply_of_mem α _ (hOs (subset_closure hz))]
      rw [Chart.chartPushedRaw_apply_of_mem α err (hOs (subset_closure hz))]
      have hb := metricNorm_le_inverse_gram g α hx (gradFun g v x - G x) hB0 (hgram z hz)
      simpa only [hp, abs_sub_comm, F, err] using hb
    have hm : eLpNorm (Chart.chartPushedRaw I α err) 2 (volume.restrict O) ≤
        eLpNorm (fun z => Real.sqrt B * ∑ i, |F i z|) 2 (volume.restrict O) := by
      apply eLpNorm_mono_ae_real
        (raw_chart_memLp herr α hO.measurableSet hOc hOs).aestronglyMeasurable
      filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
      rw [Real.norm_of_nonneg (by
        rw [Chart.chartPushedRaw_apply_of_mem α err (hOs (subset_closure hz))]
        exact Real.sqrt_nonneg _)]
      exact hpoint z hz
    refine hm.trans ?_
    change eLpNorm (Real.sqrt B • (fun z => ∑ i, |F i z|)) 2 (volume.restrict O) ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left ?_ zero_le
    calc
      eLpNorm (fun z => ∑ i, |F i z|) 2 (volume.restrict O) ≤
          ∑ i, eLpNorm (fun z => |F i z|) 2 (volume.restrict O) := by
        have heqsum : (fun z => ∑ i, |F i z|) = ∑ i, (fun z => |F i z|) := by
          ext z
          simp only [Finset.sum_apply]
        rw [heqsum]
        exact eLpNorm_sum_le (s := Finset.univ) (f := fun i z => |F i z|)
          (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [Real.norm_eq_abs] using eLpNorm_norm (F i) (hF i).aestronglyMeasurable
  refine ⟨hv, hvc, hvs, ?_, ?_⟩
  · have hs := hscalar (fun x => v x - u x) (hvLp.sub hu) hscalarzero
    rw [hcoordscalar] at hs
    exact hs.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCsC) hscalarN)
  · have hs := hscalar err herr herrzero
    refine hs.trans ((mul_le_mul' le_rfl hcoordmetric).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hCs0]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hCBC) hsumN

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
