/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1Multiplier
import RicciFlow.Analysis.Sobolev.CompactChartPartition
import RicciFlow.Analysis.Sobolev.ScalarChartPartial
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.HigherOrder
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Compact scalar localization on the native H¹ completion

Compact smooth multiplication followed by the actual scalar L² realization is compact,
without compactness of the ambient manifold. The physical L² target also supplies
orthogonal finite-rank approximation and support-preserving convergent subsequences.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma compact_orthogonal_approximation
    {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (K : X →L[ℝ] L) (hK : IsCompactOperator K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : L →L[ℝ] L,
      FiniteDimensional ℝ (LinearMap.range P.toLinearMap) ∧
      ‖P‖ ≤ 1 ∧ P.comp P = P ∧
      (∀ f b : L, ⟪P f, b⟫_ℝ = ⟪f, P b⟫_ℝ) ∧
      ‖K - P.comp K‖ ≤ ε ∧ (∀ a : X, ‖K a - P (K a)‖ ≤ ε * ‖a‖) := by
  classical
  have hc := hK.isCompact_closure_image_closedBall (f := K.toLinearMap) 1
  obtain ⟨s, _, hs, hcover⟩ := hc.finite_cover_balls hε
  let U : Submodule ℝ L := Submodule.span ℝ s
  let : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ hs
  let P := U.starProjection
  have herr : ‖K - P.comp K‖ ≤ ε := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hε.le
    intro x hx
    have hmem : K x ∈ closure (K '' Metric.closedBall 0 1) :=
      subset_closure ⟨x, by simp only [Metric.mem_closedBall, dist_zero_right, hx, le_refl], rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hmem)
    change ‖K x - U.starProjection (K x)‖ ≤ ε
    rw [← dist_eq_norm, U.dist_starProjection_eq_infDist]
    exact (Metric.infDist_le_dist_of_mem (Submodule.subset_span hy)).trans
      (Metric.mem_ball.mp hxy).le
  refine ⟨P, ?_, U.starProjection_norm_le, ?_, U.inner_starProjection_left_eq_right, herr, ?_⟩
  · change FiniteDimensional ℝ U.starProjection.range
    rw [Submodule.range_starProjection]
    infer_instance
  · exact U.starProjection_comp_starProjection_of_le le_rfl
  · intro x
    exact ((K - P.comp K).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right herr (norm_nonneg x))

private lemma compact_of_dense_core_sequences
    {C X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (i : C → X) (hi : DenseRange i) (K : X →L[ℝ] L)
    (hc : ∀ c : ℕ → C, (∀ n, ‖i (c n)‖ ≤ 2) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ b : L,
        Tendsto (fun n => K (i (c (σ n)))) atTop (𝓝 b)) : IsCompactOperator K := by
  classical
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall K.toLinearMap
    zero_lt_one).2
  apply IsSeqCompact.isCompact
  intro y hy
  have hx : ∀ n : ℕ, ∃ x : X, ‖x‖ ≤ 1 ∧ dist (y n) (K x) < 1 / (n + 1 : ℝ) := by
    intro n
    obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := Metric.mem_closure_iff.1 (hy n)
      (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨x, by simpa only [Metric.mem_closedBall, dist_zero_right] using hx, hz⟩
  choose x hx hxy using hx
  choose c hcclose using fun n : ℕ => hi.exists_dist_lt (x n)
    (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))
  have hcb (n : ℕ) : ‖i (c n)‖ ≤ 2 := by
    have hle : (1 : ℝ) / (n + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).2
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdist : dist (i (c n)) (x n) ≤ 1 := by
      rw [dist_comm]
      exact (hcclose n).le.trans hle
    have htri := norm_le_norm_add_norm_sub (x n) (i (c n))
    rw [← dist_eq_norm, dist_comm (x n)] at htri
    linarith [hx n]
  obtain ⟨σ, hσ, b, hb⟩ := hc c hcb
  have herror : Tendsto (fun n => dist (K (i (c n))) (y n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) (g := fun n : ℕ =>
      (‖K‖ + 1) * (1 / (n + 1 : ℝ)))
    · intro n
      have hK := K.lipschitzWith.dist_le_mul (i (c n)) (x n)
      change dist (K (i (c n))) (K (x n)) ≤ ‖K‖ * dist (i (c n)) (x n) at hK
      have he : dist (i (c n)) (x n) ≤ 1 / (n + 1 : ℝ) := by
        rw [dist_comm]; exact (hcclose n).le
      have ht := dist_triangle (K (i (c n))) (K (x n)) (y n)
      rw [dist_comm (K (x n))] at ht
      have hh := mul_le_mul_of_nonneg_left he (norm_nonneg K)
      nlinarith [(hxy n).le]
    · simpa only [mul_zero] using
        (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ => (‖K‖ + 1) * (1 / (n + 1 : ℝ))) atTop
            (𝓝 ((‖K‖ + 1) * 0)))
  have hby : Tendsto (fun n => y (σ n)) atTop (𝓝 b) :=
    hb.congr_dist (herror.comp hσ.tendsto_atTop)
  exact ⟨b, isClosed_closure.mem_of_tendsto hby (Eventually.of_forall fun n => hy (σ n)),
    σ, hσ, hby⟩

private lemma cauchy_of_dist_control
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {x : ℕ → X} {y : ℕ → Y} (hy : CauchySeq y) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m n, dist (x m) (x n) ≤ C * dist (y m) (y n)) : CauchySeq x := by
  rw [Metric.cauchySeq_iff] at hy ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hy (ε / (C + 1)) (by positivity)
  refine ⟨N, fun m hm n hn => (h m n).trans_lt ?_⟩
  have hd := hN m hm n hn
  have hmul := (mul_lt_mul_of_pos_right hd (by positivity : 0 < C + 1))
  rw [div_mul_cancel₀ _ (by positivity : C + 1 ≠ 0)] at hmul
  nlinarith [show 0 ≤ dist (y m) (y n) from dist_nonneg]

private lemma finiteDimensional_lp_subsingleton
    {D : Type*} [MeasurableSpace D] [Subsingleton D] [Nonempty D]
    (ν : Measure D) [IsFiniteMeasure ν] : FiniteDimensional ℝ (Lp ℝ 2 ν) := by
  classical
  apply Module.Finite.of_surjective (Lp.constₗ 2 ν ℝ)
  intro f
  let x : D := Classical.choice inferInstance
  refine ⟨f x, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) ν (f x)] with y hy
  exact hy.trans (congrArg f (Subsingleton.elim x y))

private lemma euclidean_smooth_subsequence {d : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O)
    (hOc : IsCompact (closure O)) {u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (huc : ∀ n, HasCompactSupport (u n))
    (hus : ∀ n, tsupport (u n) ⊆ O) {R : ℝ} (hR : 0 ≤ R)
    (hfn : ∀ n, eLpNorm (u n) 2 (volume.restrict O) ≤ ENNReal.ofReal R)
    (hgn : ∀ n, ∑ i : Fin d,
      eLpNorm (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1)) 2
        (volume.restrict O) ≤ ENNReal.ofReal R) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ v : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp v 2 (volume.restrict O) ∧
      Tendsto (fun n => eLpNorm (fun x => u (σ n) x - v x) 2 (volume.restrict O))
        atTop (𝓝 0) := by
  classical
  by_cases hd : d = 0
  · subst d
    let : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    let : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 0))) := inferInstance
    let : FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict O)) :=
      finiteDimensional_lp_subsingleton (volume.restrict O)
    have hm (n : ℕ) : MemLp (u n) 2 (volume.restrict O) :=
      ((hu n).continuous.memLp_of_hasCompactSupport (huc n)).restrict O
    let U (n : ℕ) := (hm n).toLp (u n)
    have hUn (n : ℕ) : U n ∈ Metric.closedBall (0 : Lp ℝ 2 (volume.restrict O)) R := by
      rw [Metric.mem_closedBall, dist_zero_right, Lp.norm_toLp]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfn n)).trans_eq
        (ENNReal.toReal_ofReal hR)
    have hball := isCompact_closedBall (0 : Lp ℝ 2 (volume.restrict O)) R
    obtain ⟨v, _, σ, hσ, hv⟩ := hball.tendsto_subseq hUn
    refine ⟨σ, hσ, v, Lp.memLp v, ?_⟩
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => u (σ n))
      (fun n => hm (σ n)) v (Lp.memLp v)).1
    simpa only [Lp.toLp_coeFn, U, Function.comp_def] using hv
  · let : NeZero d := ⟨hd⟩
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.rellich_kondrachov_W01p_seq_smooth
      hO (hOc.isBounded.subset subset_closure)
      (fun n => (hu n).of_le (by simp)) huc hus hfn hgn

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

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

omit [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma compact_raw_chart_support (α : M) {u : M → ℝ}
    (huc : HasCompactSupport u) (hus : tsupport u ⊆ (extChartAt I α).source) :
    HasCompactSupport (Chart.chartPushedRaw I α u) ∧
      tsupport (Chart.chartPushedRaw I α u) ⊆
        toEuclidean '' ((extChartAt I α) '' tsupport u) := by
  have hK : IsCompact (toEuclidean '' ((extChartAt I α) '' tsupport u)) :=
    (huc.image_of_continuousOn ((continuousOn_extChartAt (I := I) α).mono hus)).image
      (toEuclidean (E := E)).continuous
  have hs : tsupport (Chart.chartPushedRaw I α u) ⊆
      toEuclidean '' ((extChartAt I α) '' tsupport u) := by
    apply hK.isClosed.closure_subset_iff.mpr
    intro z hz
    by_contra hnot
    apply hz
    by_cases hzt : z ∈ Chart.chartTargetEuclid (I := I) α
    · exact Chart.chartPushedRaw_eq_zero_off_image_tsupport α hzt hnot
    · exact Chart.chartPushedRaw_apply_of_notMem α u hzt
  exact ⟨hK.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩


omit [T2Space M] [SigmaCompactSpace M] in
private lemma raw_chart_smooth [I.Boundaryless] (α : M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ (extChartAt I α).source) :
    ContDiff ℝ ∞ (Chart.chartPushedRaw I α f) := by
  have hs := compact_raw_chart_support α hfc hfs
  let K := toEuclidean '' ((extChartAt I α) '' tsupport f)
  have hK : IsCompact K :=
    (hfc.image_of_continuousOn ((continuousOn_extChartAt (I := I) α).mono hfs)).image
      (toEuclidean (E := E)).continuous
  have hKt : K ⊆ Chart.chartTargetEuclid (I := I) α := by
    rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, (extChartAt I α).map_source (hfs hx), rfl⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Chart.chartTargetEuclid (I := I) α
  · have hn := (Chart.chartTargetEuclid_isOpen (I := I) α).mem_nhds hy
    have hc : ContDiffOn ℝ ∞
        (fun z : Eucl => f ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)))
        (Chart.chartTargetEuclid (I := I) α) :=
      (scalarOnE_contDiffOn (I := I) α hf).comp
        (toEuclidean (E := E)).symm.contDiff.contDiffOn
        (fun z hz => by rwa [Chart.chartTargetEuclid_eq_preimage_symm] at hz)
    apply (hc.contDiffAt hn).congr_of_eventuallyEq
    filter_upwards [hn] with z hz using Chart.chartPushedRaw_apply_of_mem α f hz
  · have hn := hK.isClosed.isOpen_compl.mem_nhds (fun h => hy (hKt h))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hn] with z hz
    exact image_eq_zero_of_notMem_tsupport (fun h => hz (hs.2 h))

private lemma exists_supported_chart_norm_bound
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : M → ℝ) (hf : MemLp f 2 (riemannianVolumeMeasure I M g)),
      (∀ᵐ x ∂riemannianVolumeMeasure I M g,
        x ∉ ((chartAt H α).source ∩
          (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) → f x = 0) →
      ‖hf.toLp f‖ ≤ C * ‖chartRestrictionLp g α hO.measurableSet hOc hOs 2 (hf.toLp f)‖ := by
  obtain ⟨C, hC, h⟩ := exists_scalar_chart_bound g α hO hOc hOs
  refine ⟨C, hC, fun f hf hz => ?_⟩
  have hr : (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (hf.toLp f) : Eucl → ℝ)
      =ᵐ[volume.restrict O] Chart.chartPushedRaw I α f := by
    filter_upwards [chartRestrictionLp_coeFn g α hO.measurableSet hOc hOs 2 (hf.toLp f),
      ae_chartInverse_of_ae g α hO.measurableSet hOc hOs hf.coeFn_toLp,
      ae_restrict_mem hO.measurableSet] with z hz₁ hz₂ hzO
    rw [hz₁, hz₂, Chart.chartPushedRaw_apply_of_mem α f (hOs (subset_closure hzO))]
  have hn := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (raw_chart_memLp hf α hO.measurableSet hOc hOs).eLpNorm_ne_top) (h f hf hz)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hC)] at hn
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_ae hr]
  exact hn

variable [I.Boundaryless]

private lemma core_scalar_rep (g : SmoothRiemannianMetric I M) (S : SmoothCcTensorH1 g 0 0) :
    (scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] TensorRSField.scalar0 S.toCcTensor.toSection := by
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  exact (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).coeFn_toLp

private lemma local_core_subsequence
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (S : ℕ → SmoothCcTensorH1 g 0 0) (R : ℝ) (hR : 0 ≤ R)
    (hSn : ∀ n, ‖S n‖ ≤ R)
    (hSs : ∀ n, tsupport (TensorRSField.scalar0 (S n).toCcTensor.toSection) ⊆
      (extChartAt I α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ b : Lp ℝ 2 (riemannianVolumeMeasure I M g),
      Tendsto (fun n => scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 (S (σ n))))
        atTop (𝓝 b) := by
  classical
  let f (n : ℕ) := TensorRSField.scalar0 (S n).toCcTensor.toSection
  let q (n : ℕ) := Chart.chartPushedRaw I α (f n)
  let ι := smoothToTensorH1Compl (I := I) (M := M) g 0 0
  let Q := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
  let B := scalarChartPartialCore g α hO hOc hOs
  obtain ⟨_, _, _, _, _, _, hq, hb, _, _, _⟩ :=
    exists_scalarChartPartial_bounds g α O hO hOc hOs
  have hi (n : ℕ) : ‖ι (S n)‖ = ‖S n‖ := UniformSpace.Completion.norm_coe _
  have hqeq (n : ℕ) : (Q (ι (S n)) : Eucl → ℝ) =ᵐ[volume.restrict O] q n :=
    (hq (S n)).2.2.1
  have hqnorm (n : ℕ) : eLpNorm (q n) 2 (volume.restrict O) ≤
      ENNReal.ofReal (‖Q‖ * R) := by
    rw [← eLpNorm_congr_ae (hqeq n), ← Lp.enorm_def, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    exact (Q.le_opNorm _).trans (by rw [hi]; gcongr; exact hSn n)
  have hbnorm (n : ℕ) (i : Fin (Module.finrank ℝ E)) :
      eLpNorm (fun y => fderiv ℝ (q n) y (EuclideanSpace.single i 1)) 2
        (volume.restrict O) ≤ ENNReal.ofReal (‖B i‖ * R) := by
    rw [← eLpNorm_congr_ae (hb i (S n)).2.2.1, ← Lp.enorm_def, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    exact ((B i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hSn n) (norm_nonneg _))
  let C := (‖Q‖ + ∑ i, ‖B i‖) * R
  have hC : 0 ≤ C := by positivity
  have hc (n : ℕ) : HasCompactSupport (f n) :=
    SmoothCcTensor.scalar0_hasCompactSupport g (S n).toCcTensor
  have hqs (n : ℕ) : tsupport (q n) ⊆ O := by
    intro z hz
    obtain ⟨y, ⟨x, hx, rfl⟩, rfl⟩ :=
      (compact_raw_chart_support α (hc n) (fun x hx => (hSs n hx).1)).2 hz
    exact (hSs n hx).2
  have hfn (n : ℕ) : eLpNorm (q n) 2 (volume.restrict O) ≤ ENNReal.ofReal C :=
    (hqnorm n).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg (B i))) hR))
  have hgn (n : ℕ) : ∑ i : Fin (Module.finrank ℝ E),
      eLpNorm (fun y => fderiv ℝ (q n) y (EuclideanSpace.single i 1)) 2
        (volume.restrict O) ≤ ENNReal.ofReal C := by
    calc
      _ ≤ ∑ i, ENNReal.ofReal (‖B i‖ * R) := Finset.sum_le_sum fun i _ => hbnorm n i
      _ = ENNReal.ofReal ((∑ i, ‖B i‖) * R) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (norm_nonneg _) hR),
          Finset.sum_mul]
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg Q)) hR)
  obtain ⟨σ, hσ, v, hv, hlim⟩ := euclidean_smooth_subsequence hO hOc
    (fun n => raw_chart_smooth α (TensorRSField.scalar0_smooth _) (hc n)
      (fun x hx => (hSs n hx).1))
    (fun n => (compact_raw_chart_support α (hc n) (fun x hx => (hSs n hx).1)).1)
    hqs hC hfn hgn
  have hQlim : Tendsto (fun n => Q (ι (S (σ n)))) atTop (𝓝 (hv.toLp v)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ v hv).2
    exact hlim.congr (fun n =>
      (eLpNorm_congr_ae ((hqeq (σ n)).sub EventuallyEq.rfl)).symm)
  obtain ⟨C', hC', hcomp⟩ := exists_supported_chart_norm_bound g α hO hOc hOs
  have hU : CauchySeq (fun n => scalarH1ToL2 g (ι (S (σ n)))) := by
    apply cauchy_of_dist_control hQlim.cauchySeq (zero_le_one.trans hC')
    intro m n
    let fm := f (σ m)
    let fn := f (σ n)
    have hm := SmoothCcTensor.memLp_scalar0 g (S (σ m)).toCcTensor 2
    have hn := SmoothCcTensor.memLp_scalar0 g (S (σ n)).toCcTensor 2
    have hsub : (hm.sub hn).toLp (fun x => fm x - fn x) =
        scalarH1ToL2 g (ι (S (σ m))) - scalarH1ToL2 g (ι (S (σ n))) := by
      apply Lp.ext
      filter_upwards [(hm.sub hn).coeFn_toLp, core_scalar_rep g (S (σ m)),
        core_scalar_rep g (S (σ n)), Lp.coeFn_sub
          (scalarH1ToL2 g (ι (S (σ m)))) (scalarH1ToL2 g (ι (S (σ n))))]
        with x hx hm' hn' hs
      exact hx.trans (by simp only [hs, Pi.sub_apply, ι, hm', hn'])
    have hbound := hcomp (fun x => fm x - fn x) (hm.sub hn)
      (Eventually.of_forall fun x hx => by
        have hz (k : ℕ) : f k x = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => hx (by simpa only [extChartAt_source_eq_chartAt_source] using hSs k h))
        rw [show fm x = 0 from hz (σ m), show fn x = 0 from hz (σ n), sub_self])
    rw [hsub, map_sub] at hbound
    simpa only [dist_eq_norm, Q, ContinuousLinearMap.comp_apply] using hbound
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hU
  exact ⟨σ, hσ, b, hb⟩


private lemma local_multiplier_compact
    (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hs : tsupport φ ⊆ (extChartAt I α).source ∩
      (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) :
    IsCompactOperator ((scalarH1ToL2 g).comp (scalarH1Mul g φ hφ A B hA hB ha hb)) := by
  let L := scalarH1Mul g φ hφ A B hA hB ha hb
  apply compact_of_dense_core_sequences (smoothToTensorH1Compl g 0 0)
    (by
      change DenseRange (UniformSpace.Completion.toComplL :
        SmoothCcTensorH1 g 0 0 →L[ℝ] TensorH1Compl g 0 0)
      rw [UniformSpace.Completion.coe_toComplL]
      exact UniformSpace.Completion.denseRange_coe)
  intro S hS
  let U (n : ℕ) := scalarH1MulCore g φ hφ (S n)
  have hUn (n : ℕ) : ‖U n‖ ≤ ‖L‖ * 2 := by
    have he := scalarH1Mul_core g φ hφ A B hA hB ha hb (S n)
    have hn := (L.le_opNorm (smoothToTensorH1Compl g 0 0 (S n))).trans
      (mul_le_mul_of_nonneg_left (hS n) (norm_nonneg L))
    rw [he, smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe] at hn
    exact hn
  have hUs (n : ℕ) : tsupport (TensorRSField.scalar0 (U n).toCcTensor.toSection) ⊆
      (extChartAt I α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O := by
    simpa only [U, scalarH1MulCore, SmoothCcTensor.scalar0_ofScalar] using
      (tsupport_mul_subset_left (f := φ)
        (g := TensorRSField.scalar0 (S n).toCcTensor.toSection)).trans hs
  obtain ⟨σ, hσ, b, hlim⟩ := local_core_subsequence g α hO hOc hOs U (‖L‖ * 2)
    (mul_nonneg (norm_nonneg L) (by norm_num)) hUn hUs
  refine ⟨σ, hσ, b, ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, scalarH1Mul_core, U] using hlim


private lemma multiplier_scalar_ae
    (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    (scalarH1ToL2 g (scalarH1Mul g φ hφ A B hA hB ha hb a) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] fun x => φ x * scalarH1ToL2 g a x := by
  obtain ⟨hp, he⟩ := scalarH1Mul_scalar g φ hφ A B hA hB ha hb a
  rw [he]
  exact hp.coeFn_toLp

private lemma compact_multiplier
    (g : SmoothRiemannianMetric I M) (ρ : M → ℝ)
    (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hc : HasCompactSupport ρ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |ρ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g ρ x) (gradFun g ρ x)) ≤ B) :
    IsCompactOperator ((scalarH1ToL2 g).comp (scalarH1Mul g ρ hρ A B hA hB ha hb)) := by
  classical
  obtain ⟨N, α, O, θ, W, _, hKW, _, hθ, hsum⟩ :=
    DifferentialGeometry.Analysis.exists_smooth_compact_chart_partition
      (I := I) hc isOpen_univ (subset_univ _)
  let φ (j : Fin N) (x : M) := θ j x * ρ x
  have hφ (j : Fin N) : ContMDiff I 𝓘(ℝ) ∞ (φ j) := (hθ j).2.2.2.2.1.mul hρ
  have hφc (j : Fin N) : HasCompactSupport (φ j) := (hθ j).2.2.2.2.2.1.mul_right
  choose Aj Bj hAj hBj haj hbj using
    (fun j => exists_scalarH1Mul_bounds_of_compactSupport g (φ j) (hφ j) (hφc j))
  let K (j : Fin N) := (scalarH1ToL2 g).comp
    (scalarH1Mul g (φ j) (hφ j) (Aj j) (Bj j) (hAj j) (hBj j) (haj j) (hbj j))
  have hK (j : Fin N) : IsCompactOperator (K j) := by
    apply local_multiplier_compact g (φ j) (hφ j) (Aj j) (Bj j)
      (hAj j) (hBj j) (haj j) (hbj j) (α j)
      (hθ j).1 (hθ j).2.1 (hθ j).2.2.1
    exact tsupport_mul_subset_left.trans (hθ j).2.2.2.2.2.2.1
  have he : (scalarH1ToL2 g).comp (scalarH1Mul g ρ hρ A B hA hB ha hb) = ∑ j, K j := by
    apply ContinuousLinearMap.ext
    intro a
    apply Lp.ext
    simp only [sum_apply, ContinuousLinearMap.comp_apply]
    have hparts : ∀ᵐ x ∂riemannianVolumeMeasure I M g, ∀ j, (K j a : M → ℝ) x =
        φ j x * scalarH1ToL2 g a x := ae_all_iff.mpr fun j =>
      multiplier_scalar_ae g (φ j) (hφ j) (Aj j) (Bj j)
        (hAj j) (hBj j) (haj j) (hbj j) a
    filter_upwards [multiplier_scalar_ae g ρ hρ A B hA hB ha hb a,
      Lp.coeFn_finsetSum Finset.univ (fun j => K j a), hparts] with x hx hs hp
    rw [hx, hs]
    simp only [Finset.sum_apply]
    simp_rw [hp]
    by_cases hz : ρ x = 0
    · simp only [φ, hz, mul_zero, zero_mul, Finset.sum_const_zero]
    · calc
        ρ x * scalarH1ToL2 g a x = (∑ j, θ j x) * (ρ x * scalarH1ToL2 g a x) := by
          rw [hsum x (hKW (subset_tsupport _ hz)), one_mul]
        _ = ∑ j, φ j x * scalarH1ToL2 g a x := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          exact (mul_assoc _ _ _).symm
  rw [he]
  exact (compactOperator (RingHom.id ℝ) (TensorH1Compl g 0 0)
    (Lp ℝ 2 (riemannianVolumeMeasure I M g))).sum_mem fun j _ => hK j


private lemma lp_norm_sq_physical {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {f : D → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [Real.inner_apply, hx, pow_two]

private lemma compact_supported_subsequence
    (g : SmoothRiemannianMetric I M) (ρ : M → ℝ)
    (K : TensorH1Compl g 0 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hK : IsCompactOperator K)
    (he : ∀ a, ∃ hp : MemLp (fun x => ρ x * scalarH1ToL2 g a x) 2
      (riemannianVolumeMeasure I M g), K a = hp.toLp (fun x => ρ x * scalarH1ToL2 g a x))
    (a : ℕ → TensorH1Compl g 0 0) (R : ℝ) (ha : ∀ n, ‖a n‖ ≤ R) :
    ∃ (σ : ℕ → ℕ) (b : Lp ℝ 2 (riemannianVolumeMeasure I M g)), StrictMono σ ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ tsupport ρ → b x = 0) ∧
      Tendsto (fun n => K (a (σ n))) atTop (𝓝 b) ∧
      (∀ n, Integrable (fun x => (ρ x * scalarH1ToL2 g (a (σ n)) x - b x) ^ 2)
        (riemannianVolumeMeasure I M g)) ∧
      Tendsto (fun n => ∫ x, (ρ x * scalarH1ToL2 g (a (σ n)) x - b x) ^ 2
        ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) := by
  have hc := hK.isCompact_closure_image_closedBall (f := K.toLinearMap) R
  obtain ⟨b, _, σ, hσ, hb⟩ := hc.tendsto_subseq
    (fun n => subset_closure ⟨a n, by
      simpa only [Metric.mem_closedBall, dist_zero_right] using ha n, rfl⟩)
  choose hp hpEq using fun n => he (a (σ n))
  have hraw (n : ℕ) : (K (a (σ n)) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      fun x => ρ x * scalarH1ToL2 g (a (σ n)) x := by
    rw [hpEq n]
    exact (hp n).coeFn_toLp
  obtain ⟨τ, _, hτ⟩ := (tendstoInMeasure_of_tendsto_Lp hb).exists_seq_tendsto_ae
  have hsupport : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ tsupport ρ → b x = 0 := by
    filter_upwards [hτ, ae_all_iff.mpr hraw] with x hx hr
    intro hxs
    have hz := image_eq_zero_of_notMem_tsupport hxs
    have hn : (fun n => (K (a (σ (τ n)))) x) = fun _ => (0 : ℝ) := by
      funext n
      rw [hr, hz, zero_mul]
    change Tendsto (fun n => (K (a (σ (τ n)))) x) atTop (𝓝 (b x)) at hx
    rw [hn] at hx
    exact tendsto_nhds_unique hx tendsto_const_nhds
  have hmem (n : ℕ) := (hp n).sub (Lp.memLp b)
  have hdiff (n : ℕ) : (hmem n).toLp (fun x => ρ x * scalarH1ToL2 g (a (σ n)) x - b x) =
      K (a (σ n)) - b := by
    apply Lp.ext
    filter_upwards [(hmem n).coeFn_toLp, Lp.coeFn_sub (K (a (σ n))) b, hraw n] with x hx hy hz
    change ((hmem n).toLp (fun x => ρ x * scalarH1ToL2 g (a (σ n)) x - b x) : M → ℝ) x =
      ρ x * scalarH1ToL2 g (a (σ n)) x - b x at hx
    exact hx.trans (by simp only [hy, Pi.sub_apply, hz])
  refine ⟨σ, b, hσ, hsupport, hb, fun n => (hmem n).integrable_sq, ?_⟩
  have hnorm := (hb.sub_const b).norm.pow 2
  simp only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hnorm
  convert hnorm using 1
  funext n
  change _ = ‖K (a (σ n)) - b‖ ^ 2
  rw [← hdiff n, lp_norm_sq_physical]

/-- Compact smooth localization of the native scalar H¹ completion is compact in actual
Riemannian L², with orthogonal finite-rank approximation and supported physical limits. -/
theorem exists_scalarH1_compact_cutoff
    (g : SmoothRiemannianMetric I M)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρc : HasCompactSupport ρ) :
  let μ := riemannianVolumeMeasure I M g
  let X := TensorH1Compl g 0 0
  let L := Lp ℝ 2 μ
  ∃ A B : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B,
    ∃ ha : ∀ x, |ρ x| ≤ A,
    ∃ hgrad : ∀ x, Real.sqrt (g.inner x (gradFun g ρ x) (gradFun g ρ x)) ≤ B,
    let Lρ := scalarH1Mul g ρ hρ A B hA hB ha hgrad
    let K : X →L[ℝ] L := (scalarH1ToL2 g).comp Lρ
    IsCompactOperator K ∧
    (∀ a : X,
      ∃ hp : MemLp (fun x => ρ x * scalarH1ToL2 g a x) 2 μ,
        K a = hp.toLp (fun x => ρ x * scalarH1ToL2 g a x) ∧
        Integrable (fun x => (ρ x * scalarH1ToL2 g a x) ^ 2) μ ∧
        ‖K a‖ ^ 2 = ∫ x, (ρ x * scalarH1ToL2 g a x) ^ 2 ∂μ) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ P : L →L[ℝ] L,
        FiniteDimensional ℝ (LinearMap.range P.toLinearMap) ∧
        ‖P‖ ≤ 1 ∧ P.comp P = P ∧
        (∀ f b : L, ⟪P f, b⟫_ℝ = ⟪f, P b⟫_ℝ) ∧
        ‖K - P.comp K‖ ≤ ε ∧
        (∀ a : X, ‖K a - P (K a)‖ ≤ ε * ‖a‖)) ∧
    (∀ (a : ℕ → X) (R : ℝ), (∀ n, ‖a n‖ ≤ R) →
      ∃ (σ : ℕ → ℕ) (b : L), StrictMono σ ∧
        (∀ᵐ x ∂μ, x ∉ tsupport ρ → b x = 0) ∧
        Tendsto (fun n => K (a (σ n))) atTop (𝓝 b) ∧
        (∀ n, Integrable (fun x => (ρ x * scalarH1ToL2 g (a (σ n)) x - b x) ^ 2) μ) ∧
        Tendsto (fun n => ∫ x, (ρ x * scalarH1ToL2 g (a (σ n)) x - b x) ^ 2 ∂μ)
          atTop (𝓝 0)) := by
  obtain ⟨A, B, hA, hB, ha, hgrad⟩ :=
    exists_scalarH1Mul_bounds_of_compactSupport g ρ hρ hρc
  refine ⟨A, B, hA, hB, ha, hgrad, ?_⟩
  dsimp only
  have hK := compact_multiplier g ρ hρ hρc A B hA hB ha hgrad
  refine ⟨hK, ?_, fun ε hε => compact_orthogonal_approximation _ hK hε, ?_⟩
  · intro a
    obtain ⟨hp, he⟩ := scalarH1Mul_scalar g ρ hρ A B hA hB ha hgrad a
    refine ⟨hp, he, hp.integrable_sq, ?_⟩
    change ‖scalarH1ToL2 g (scalarH1Mul g ρ hρ A B hA hB ha hgrad a)‖ ^ 2 = _
    rw [he, lp_norm_sq_physical]
  · exact compact_supported_subsequence g ρ _ hK
      (scalarH1Mul_scalar g ρ hρ A B hA hB ha hgrad)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
