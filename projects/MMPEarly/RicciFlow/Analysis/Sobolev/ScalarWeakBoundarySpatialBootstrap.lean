/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryInteriorRegularity
import RicciFlow.Analysis.Sobolev.ScalarH1CountableCore
import RicciFlow.Analysis.Sobolev.ScalarH1Locality
import DifferentialGeometry.Analysis.Sobolev.WeakDerivativeCommutation
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakPartialSource
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Commutation
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Higher spatial regularity on native moving Ricci cylinders

Localized native H¹ reconstruction and measurable lifting for the differentiated
coordinate equation. All data remain in the original physical scalar carriers.
-/

noncomputable section

open Bundle Manifold MeasureTheory Filter Function Set
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open scoped InnerProductSpace RealInnerProductSpace Matrix
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Laplacian.MetricExtension

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma integral_sq_eq_norm_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [← Lp.norm_toLp f hf]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx]

private lemma smooth_grad_length_memLp (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
      (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let Z := gradG g ⟨f, hf⟩
  have hc : Continuous (fun x => Real.sqrt (g.inner x (Z x) (Z x))) :=
    Real.continuous_sqrt.comp (TangentBundle.continuous_g_inner_of_smooth_sections g Z Z)
  apply hc.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hfc
  intro x hx
  by_contra hn
  have hz : gradFun g f x = 0 := by
    by_contra hne
    exact hn (support_gradFun_subset g f hne)
  apply hx
  change Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) = 0
  simp only [hz, map_zero, Real.sqrt_zero]

private def compactScalar (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) : TensorH1Compl g 0 0 :=
  smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f hf hfc⟩

private lemma compactScalar_coe (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    (scalarH1ToL2 g (compactScalar g hf hfc) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f := by
  rw [compactScalar, scalarH1ToL2_smoothToTensorH1Compl]
  simpa only [SmoothCcTensor.scalar0_ofScalar] using
    (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g f hf hfc) 2).coeFn_toLp

private lemma compactScalar_norm_le (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    ‖compactScalar g hf hfc‖ ≤
      (eLpNorm f 2 (riemannianVolumeMeasure I M g)).toReal +
      (eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
        (riemannianVolumeMeasure I M g)).toReal := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hfm : MemLp f 2 (riemannianVolumeMeasure I M g) :=
    hf.continuous.memLp_of_hasCompactSupport hfc
  have hG := smooth_grad_length_memLp g hf hfc
  have hsq : ‖compactScalar g hf hfc‖ ^ 2 =
      (eLpNorm f 2 (riemannianVolumeMeasure I M g)).toReal ^ 2 +
      (eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
        (riemannianVolumeMeasure I M g)).toReal ^ 2 := by
    rw [compactScalar, smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
      ← real_inner_self_eq_norm_sq, SmoothCcTensorH1.inner_eq_scalar0_energy,
      SmoothCcTensor.scalar0_ofScalar, ← integral_sq_eq_norm_sq hfm,
      ← integral_sq_eq_norm_sq hG]
    congr 1
    · apply integral_congr_ae
      exact Eventually.of_forall fun x => (pow_two (f x)).symm
    · apply integral_congr_ae
      exact Eventually.of_forall fun x =>
        (Real.sq_sqrt (metric_inner_self_nonneg g x (gradFun g f x))).symm
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm f 2 (riemannianVolumeMeasure I M g)),
    ENNReal.toReal_nonneg (a := eLpNorm
      (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
        (riemannianVolumeMeasure I M g)), norm_nonneg (compactScalar g hf hfc)]

private lemma smooth_chartPullback_norm_bound (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : Eucl → ℝ) (_hψ : ContDiff ℝ ∞ ψ)
      (_hψc : HasCompactSupport ψ) (_hψs : tsupport ψ ⊆ O),
      ∃ (hv : ContMDiff I 𝓘(ℝ) ∞ (Chart.chartPullback I α ψ))
        (hvc : HasCompactSupport (Chart.chartPullback I α ψ)),
        ‖compactScalar g hv hvc‖ ≤ C * (iteratedWeakSobolevNorm 1 2 ψ O).toReal := by
  obtain ⟨C, hC, hb⟩ := IntrinsicLp.exists_chartPullback_metricL2_error_bound g α hO hOc hOs
  refine ⟨2 * C, mul_nonneg (by norm_num) (zero_le_one.trans hC), ?_⟩
  intro ψ hψ hψc hψs
  have h0 : MemLp (fun x : M => Real.sqrt (g.inner x (0 : TangentSpace I x) 0)) 2
      (riemannianVolumeMeasure I M g) := by simp
  obtain ⟨hv, hvc, _, hscalar, hgrad⟩ := hb 0 0
    (IntrinsicLp.HasWeakRiemannianGradLp.zero g) MemLp.zero h0 (by simp)
    (Eventually.of_forall fun _ _ => rfl) ψ hψ hψc hψs
  have hW := MemWkp_of_smooth_compactSupport hO hψ hψc hψs (by norm_num : (1 : ℝ≥0∞) ≤ 2) 1
  have hneg : iteratedWeakSobolevNorm 1 2 (fun z => Chart.chartPushedRaw I α 0 z - ψ z) O =
      iteratedWeakSobolevNorm 1 2 ψ O := by
    have he : (fun z => Chart.chartPushedRaw I α 0 z - ψ z) = (-1 : ℝ) • ψ := by
      funext z
      simp [Chart.chartPushedRaw]
    rw [he]
    change iteratedWeakSobolevNorm 1 2 (fun z => (-1 : ℝ) * ψ z) O = _
    rw [wkpNorm_const_smul (by norm_num) hO hW (-1)]
    norm_num
  simp only [Pi.zero_apply, sub_zero, hneg] at hscalar hgrad
  have hfinite : ENNReal.ofReal C * iteratedWeakSobolevNorm 1 2 ψ O ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wkpNorm_lt_top_of_memWkp hW).ne
  have hs := ENNReal.toReal_mono hfinite hscalar
  have hg := ENNReal.toReal_mono hfinite hgrad
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hC)] at hs hg
  refine ⟨hv, hvc, (compactScalar_norm_le g hv hvc).trans ?_⟩
  nlinarith

private lemma compactScalar_sub (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hhc : HasCompactSupport h) :
    compactScalar g (hf.sub hh) (hfc.sub hhc) =
      compactScalar g hf hfc - compactScalar g hh hhc := by
  apply scalarH1ToL2_injective g
  apply Lp.ext
  rw [map_sub]
  filter_upwards [compactScalar_coe g (hf.sub hh) (hfc.sub hhc),
    compactScalar_coe g hf hfc, compactScalar_coe g hh hhc,
    Lp.coeFn_sub (scalarH1ToL2 g (compactScalar g hf hfc))
      (scalarH1ToL2 g (compactScalar g hh hhc))] with x hx hy hz hs
  rw [hx, hs, Pi.sub_apply, hy, hz]

omit [FiniteDimensional ℝ E] in
private lemma sobolev_sub_comm {O : Set Eucl} (hO : IsOpen O)
    {f h : Eucl → ℝ} (hf : MemWkp 1 2 f O) (hh : MemWkp 1 2 h O) :
    iteratedWeakSobolevNorm 1 2 (fun x => f x - h x) O =
      iteratedWeakSobolevNorm 1 2 (fun x => h x - f x) O := by
  simpa only [neg_one_mul, neg_sub, enorm_neg, enorm_one, one_mul] using
    wkpNorm_const_smul (by norm_num) hO (hh.sub (by norm_num) hO hf) (-1)

private lemma ae_zero_of_tendsto_Lp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) (f : ℕ → Lp ℝ 2 μ) {v : Lp ℝ 2 μ}
    (ht : Tendsto f atTop (𝓝 v)) (hz : ∀ n, ∀ᵐ x ∂μ, x ∈ s → f n x = 0) :
    ∀ᵐ x ∂μ, x ∈ s → v x = 0 := by
  let J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict s) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa using Measure.restrict_le_self)
  have hJ (n) : J (f n) = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      (by simpa using (Measure.restrict_le_self (μ := μ) (s := s))) (f n),
      ae_restrict_of_ae (hz n), ae_restrict_mem hs,
      Lp.coeFn_zero ℝ 2 (μ.restrict s)] with x hx hh hxs hzero
    exact hx.trans ((hh hxs).trans hzero.symm)
  have hJv : J v = 0 := by
    apply tendsto_nhds_unique (J.continuous.tendsto v |>.comp ht)
    simpa only [Function.comp_def, hJ] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Lp ℝ 2 (μ.restrict s))) atTop (𝓝 0))
  have he : ∀ᵐ x ∂μ.restrict s, v x = 0 := by
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      (by simpa using (Measure.restrict_le_self (μ := μ) (s := s))) v,
      Lp.coeFn_zero ℝ 2 (μ.restrict s)] with x hx hz
    rw [show Lp.LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      (by simpa using (Measure.restrict_le_self (μ := μ) (s := s))) v = 0 from hJv] at hx
    exact hx.symm.trans hz
  exact (ae_restrict_iff' hs).mp he

private lemma exists_native_chartPullback (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Eucl → ℝ), MemWkp 1 2 f O → tsupport f ⊆ O →
      ∃ w : TensorH1Compl g 0 0,
        (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g w) : Eucl → ℝ)
          =ᵐ[volume.restrict O] f ∧
        (∀ᵐ x ∂riemannianVolumeMeasure I M g,
          x ∉ ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) →
            scalarH1ToL2 g w x = 0) ∧
        ‖w‖ ≤ C * (iteratedWeakSobolevNorm 1 2 f O).toReal := by
  classical
  obtain ⟨C, hC, hb⟩ := smooth_chartPullback_norm_bound g α hO hOc hOs
  refine ⟨C, hC, ?_⟩
  intro f hf hfs
  have hfc : HasCompactSupport f :=
    hOc.of_isClosed_subset (isClosed_tsupport _) (hfs.trans subset_closure)
  let ε := fun j : ℕ => (1 : ℝ) / (j + 1)
  have hε : ∀ j, 0 < ε j := fun j => by dsimp [ε]; positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose φ hφ hφc hφs herr using fun j =>
    hf.exists_smooth_compactSupport_approx hO 1 2 (by norm_num) (by norm_num) hfc hfs (ε j) (hε j)
  choose hv hvc hbound using fun j => hb (φ j) (hφ j) (hφc j) (hφs j)
  let v := fun j => compactScalar g (hv j) (hvc j)
  have hφW : ∀ j, MemWkp 1 2 (φ j) O := fun j =>
    MemWkp_of_smooth_compactSupport hO (hφ j) (hφc j) (hφs j) (by norm_num) 1
  have hd (j k : ℕ) : dist (v j) (v k) ≤ C * (ε j + ε k) := by
    have hs : tsupport (fun x => φ j x - φ k x) ⊆ O :=
      (tsupport_sub _ _).trans (union_subset (hφs j) (hφs k))
    obtain ⟨hvd, hvdc, hbd⟩ := hb _ ((hφ j).sub (hφ k)) ((hφc j).sub (hφc k)) hs
    have hdiff : iteratedWeakSobolevNorm 1 2 (fun x => φ j x - φ k x) O ≤
        ENNReal.ofReal (ε j + ε k) := by
      have ht := wkpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) hO
        ((hφW j).sub (by norm_num) hO hf) (hf.sub (by norm_num) hO (hφW k))
      simp only [sub_add_sub_cancel] at ht
      rw [sobolev_sub_comm hO (hφW j) hf] at ht
      exact ht.trans ((add_le_add (herr j) (herr k)).trans_eq
        (ENNReal.ofReal_add (hε j).le (hε k).le).symm)
    have hr := ENNReal.toReal_mono (by simp) hdiff
    rw [ENNReal.toReal_ofReal (add_nonneg (hε j).le (hε k).le)] at hr
    have he : Chart.chartPullback I α (fun z => φ j z - φ k z) =
        Chart.chartPullback I α (φ j) - Chart.chartPullback I α (φ k) := by
      funext x
      simp only [Pi.sub_apply, Chart.chartPullback]
      split_ifs <;> simp
    have hec : compactScalar g hvd hvdc = v j - v k := by
      apply scalarH1ToL2_injective g
      apply Lp.ext
      rw [map_sub]
      filter_upwards [compactScalar_coe g hvd hvdc, compactScalar_coe g (hv j) (hvc j),
        compactScalar_coe g (hv k) (hvc k),
        Lp.coeFn_sub (scalarH1ToL2 g (v j)) (scalarH1ToL2 g (v k))] with x hx hj hk hsub
      rw [hx, hsub, Pi.sub_apply]
      change _ = scalarH1ToL2 g (compactScalar g (hv j) (hvc j)) x -
        scalarH1ToL2 g (compactScalar g (hv k) (hvc k)) x
      rw [hj, hk]
      exact congrFun he x
    rw [dist_eq_norm, ← hec]
    exact hbd.trans (mul_le_mul_of_nonneg_left hr hC)
  have hc : CauchySeq v := by
    apply Metric.cauchySeq_iff.mpr
    intro δ hδ
    have ht : Tendsto (fun j => C * (ε j + ε j)) atTop (𝓝 0) := by
      simpa only [zero_add, mul_zero] using (hεt.add hεt).const_mul C
    obtain ⟨n, hn⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
    exact ⟨n, fun j hj k hk => (hd j k).trans_lt (by have := hn j hj; have := hn k hk; nlinarith)⟩
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
  have hR (j) : R (v j) = (hφW j).memLp.toLp (φ j) := by
    apply Lp.ext
    have ha := Chart.ae_chartInverse_eq_of_chartPullback g α hO.measurableSet hOc hOs
      (compactScalar_coe g (hv j) (hvc j))
    exact (chartRestrictionLp_coeFn g α hO.measurableSet hOc hOs 2
      (scalarH1ToL2 g (v j))).trans (ha.trans ((hφW j).memLp.coeFn_toLp).symm)
  have hRt : Tendsto (fun j => R (v j)) atTop (𝓝 (hf.memLp.toLp f)) := by
    apply Metric.tendsto_atTop.mpr
    intro δ hδ
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hεt.eventually (gt_mem_nhds hδ))
    refine ⟨n, fun j hj => ?_⟩
    rw [hR, dist_comm, dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
    have he := (eLpNorm_le_wkpNorm 1 2 O _).trans (herr j)
    have hr := ENNReal.toReal_mono (by simp) he
    rw [ENNReal.toReal_ofReal (hε j).le] at hr
    exact hr.trans_lt (hn j hj)
  have hRw : R w = hf.memLp.toLp f :=
    tendsto_nhds_unique (R.continuous.tendsto w |>.comp hw) hRt
  refine ⟨w, ?_, ?_, ?_⟩
  · change (R w : Eucl → ℝ) =ᵐ[volume.restrict O] f
    rw [hRw]
    exact hf.memLp.coeFn_toLp
  · have hW : IsOpen ((chartAt H α).source ∩
        (fun x : M => toEuclidean (extChartAt I α x)) ⁻¹' O) := by
      have hc : ContinuousOn (fun x : M => toEuclidean (extChartAt I α x))
          (chartAt H α).source := by
        simpa only [extChartAt_source, Function.comp_def] using
          (toEuclidean (E := E)).continuous.comp_continuousOn (continuousOn_extChartAt (I := I) α)
      exact hc.isOpen_inter_preimage (chartAt H α).open_source hO
    apply ae_zero_of_tendsto_Lp hW.measurableSet.compl (fun j => scalarH1ToL2 g (v j))
      ((scalarH1ToL2 g).continuous.tendsto w |>.comp hw)
    intro j
    filter_upwards [compactScalar_coe g (hv j) (hvc j)] with x hx hxW
    rw [hx]
    by_cases hxs : x ∈ (chartAt H α).source
    · rw [Chart.chartPullback_apply_of_mem α _ hxs]
      exact image_eq_zero_of_notMem_tsupport fun hz => hxW ⟨hxs, hφs j hz⟩
    · exact Chart.chartPullback_apply_of_notMem α _ hxs
  · have hn (j : ℕ) : ‖v j‖ ≤ C * ((iteratedWeakSobolevNorm 1 2 f O).toReal + ε j) := by
      have ht := wkpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) hO hf
        ((hφW j).sub (by norm_num) hO hf)
      simp only [add_sub_cancel] at ht
      rw [sobolev_sub_comm hO (hφW j) hf] at ht
      have he := ht.trans (add_le_add le_rfl (herr j))
      have hr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(wkpNorm_lt_top_of_memWkp hf).ne, by simp⟩) he
      rw [ENNReal.toReal_add (wkpNorm_lt_top_of_memWkp hf).ne (by simp),
        ENNReal.toReal_ofReal (hε j).le] at hr
      exact (hbound j).trans (mul_le_mul_of_nonneg_left hr hC)
    have hr : Tendsto (fun j => C * ((iteratedWeakSobolevNorm 1 2 f O).toReal + ε j))
        atTop (𝓝 (C * (iteratedWeakSobolevNorm 1 2 f O).toReal)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add hεt).const_mul C
    exact le_of_tendsto_of_tendsto' (continuous_norm.tendsto w |>.comp hw) hr hn
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma ae_map_chartInverse_iff (α : M) (μ : Measure E)
    (hμ : ∀ᵐ y ∂μ, y ∈ (extChartAt I α).target) {P : M → Prop} :
    (∀ᵐ x ∂μ.map (extChartAt I α).symm, P x) ↔
      ∀ᵐ y ∂μ, P ((extChartAt I α).symm y) := by
  let T := (extChartAt I α).target
  have hT : MeasurableSet T := measurableSet_extChartAt_target (I := I) α
  let p : PartialHomeomorph M E :=
    { toPartialEquiv := extChartAt I α
      continuousOn_toFun := continuousOn_extChartAt α
      continuousOn_invFun := continuousOn_extChartAt_symm α }
  let s : T → M := fun y => (extChartAt I α).symm y
  have hs : MeasurableEmbedding s := by
    apply p.symm.isEmbedding_restrict.measurableEmbedding
    have hrange : Set.range s = (extChartAt I α).source := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (extChartAt I α).map_target y.property
      · intro hx
        exact ⟨⟨extChartAt I α x, (extChartAt I α).map_source hx⟩,
          (extChartAt I α).left_inv hx⟩
    change MeasurableSet (Set.range s)
    rw [hrange, extChartAt_source]
    exact (chartAt H α).open_source.measurableSet
  let η : Measure T := Measure.comap Subtype.val μ
  have hmap : Measure.map (Subtype.val : T → E) η = μ := by
    rw [map_comap_subtype_coe hT]
    exact Measure.restrict_eq_self_of_ae_mem hμ
  have hinv : AEMeasurable (extChartAt I α).symm μ := by
    have ht : AEMeasurable (extChartAt I α).symm (μ.restrict T) :=
      (continuousOn_extChartAt_symm (I := I) α).aemeasurable hT
    rwa [Measure.restrict_eq_self_of_ae_mem hμ] at ht
  have hsmap : Measure.map s η = μ.map (extChartAt I α).symm := by
    calc
      _ = (Measure.map (Subtype.val : T → E) η).map (extChartAt I α).symm :=
        (AEMeasurable.map_map_of_aemeasurable
          (by simpa only [hmap] using hinv) measurable_subtype_coe.aemeasurable).symm
      _ = _ := by rw [hmap]
  calc
    (∀ᵐ x ∂μ.map (extChartAt I α).symm, P x) ↔ ∀ᵐ y ∂η, P (s y) := by
      rw [← hsmap]
      exact hs.ae_map_iff
    _ ↔ ∀ᵐ y ∂μ, P ((extChartAt I α).symm y) := by
      rw [← hmap]
      exact ((MeasurableEmbedding.subtype_coe hT).ae_map_iff
        (μ := η) (p := fun y => P ((extChartAt I α).symm y))).symm

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma ae_chartLocalMeasure_of_ae (g : SmoothRiemannianMetric I M) (α : M)
    {P : M → Prop}
    (hP : ∀ᵐ y ∂(modelHaar (E := E)).restrict (extChartAt I α).target,
      P ((extChartAt I α).symm y)) : ∀ᵐ x ∂chartLocalMeasure g α, P x := by
  let ν := (modelHaar (E := E)).restrict (extChartAt I α).target
  let d : E → ℝ≥0∞ := fun y => ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y))
  have htarget : ∀ᵐ y ∂ν.withDensity d, y ∈ (extChartAt I α).target :=
    (withDensity_absolutelyContinuous ν d).ae_le
      (ae_restrict_mem (measurableSet_extChartAt_target (I := I) α))
  exact (ae_map_chartInverse_iff α (ν.withDensity d) htarget).mpr
    ((withDensity_absolutelyContinuous ν d).ae_le hP)


omit [I.Boundaryless] in
private lemma ae_on_chart_of_ae_inverse (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {W : Set M} (hW : MeasurableSet W) (hWs : W ⊆ (extChartAt I α).source)
    (hWO : ∀ x ∈ W, toEuclidean (extChartAt I α x) ∈ O) {P : M → Prop}
    (hP : ∀ᵐ z ∂volume.restrict O,
      P ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict W, P x := by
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
  have hWK : W ⊆ K := by
    intro x hx
    refine ⟨extChartAt I α x, ?_, (extChartAt I α).left_inv (hWs hx)⟩
    exact ⟨toEuclidean (extChartAt I α x), subset_closure (hWO x hx),
      ContinuousLinearEquiv.symm_apply_apply _ _⟩
  have hEucl := (ae_restrict_iff' hO).mp hP
  have hemb : MeasurableEmbedding (toEuclidean (E := E)) :=
    (toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← map_toEuclidean_modelHaar_eq_volume (E := E), hemb.ae_map_iff] at hEucl
  have hlocal : ∀ᵐ x ∂chartLocalMeasure g α, x ∈ W → P x := by
    apply ae_chartLocalMeasure_of_ae g α
    filter_upwards [ae_restrict_of_ae hEucl,
      ae_restrict_mem (measurableSet_extChartAt_target (I := I) α)] with y hy hyt hxW
    have hz := hWO _ hxW
    rw [(extChartAt I α).right_inv hyt] at hz
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy hz
  have hKae : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict K, x ∈ W → P x := by
    rw [riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g α hK hKs]
    exact ae_restrict_of_ae hlocal
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hWK hKae, ae_restrict_mem hW]
    with x hx hxW
  exact hx hxW


private lemma chart_pullback_eq_of_restriction (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (w : TensorH1Compl g 0 0) {f : Eucl → ℝ} (hfs : tsupport f ⊆ O)
    (he : (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g w) : Eucl → ℝ)
      =ᵐ[volume.restrict O] f)
    (hz : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) →
        scalarH1ToL2 g w x = 0) :
    (scalarH1ToL2 g w : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      Chart.chartPullback I α f := by
  let W := (chartAt H α).source ∩ (fun x : M => toEuclidean (extChartAt I α x)) ⁻¹' O
  have hW : IsOpen W := by
    have hc : ContinuousOn (fun x : M => toEuclidean (extChartAt I α x))
        (chartAt H α).source := by
      simpa only [extChartAt_source, Function.comp_def] using
        (toEuclidean (E := E)).continuous.comp_continuousOn (continuousOn_extChartAt (I := I) α)
    exact hc.isOpen_inter_preimage (chartAt H α).open_source hO
  have heW : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict W,
      scalarH1ToL2 g w x = Chart.chartPullback I α f x := by
    apply ae_on_chart_of_ae_inverse g α hO.measurableSet hOc hOs hW.measurableSet
      (by simpa only [extChartAt_source] using (inter_subset_left : W ⊆ _))
      (fun _ hx => hx.2)
    filter_upwards [he, chartRestrictionLp_coeFn g α hO.measurableSet hOc hOs 2
      (scalarH1ToL2 g w), ae_restrict_mem hO.measurableSet] with z hz hr hzo
    rw [← hr, hz]
    have hzt : (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target := by
      obtain ⟨y, hy, rfl⟩ := hOs (subset_closure hzo)
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy
    have hxs : (extChartAt I α).symm ((toEuclidean (E := E)).symm z) ∈
        (chartAt H α).source := by
      simpa only [extChartAt_source] using (extChartAt I α).map_target hzt
    rw [Chart.chartPullback_apply_of_mem α f hxs, (extChartAt I α).right_inv hzt,
      ContinuousLinearEquiv.apply_symm_apply]
  filter_upwards [(ae_restrict_iff' hW.measurableSet).mp heW, hz] with x hx hz
  by_cases hxW : x ∈ W
  · exact hx hxW
  · rw [hz hxW]
    symm
    by_cases hxs : x ∈ (chartAt H α).source
    · rw [Chart.chartPullback_apply_of_mem α f hxs]
      exact image_eq_zero_of_notMem_tsupport fun hs => hxW ⟨hxs, hfs hs⟩
    · exact Chart.chartPullback_apply_of_notMem α f hxs

private lemma exists_chartPullback_native (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Eucl → ℝ), MemWkp 1 2 f O → tsupport f ⊆ O →
      ∃ w : TensorH1Compl g 0 0,
        (scalarH1ToL2 g w : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
          Chart.chartPullback I α f ∧
        ‖w‖ ≤ C * (iteratedWeakSobolevNorm 1 2 f O).toReal := by
  obtain ⟨C, hC, hb⟩ := exists_native_chartPullback g α hO hOc hOs
  refine ⟨C, hC, ?_⟩
  intro f hf hfs
  obtain ⟨w, hw, hz, hn⟩ := hb f hf hfs
  exact ⟨w, chart_pullback_eq_of_restriction g α hO hOc hOs w hfs hw hz, hn⟩

private lemma exists_measurable_native_lift
    {X L Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace Y] {ν : Measure Y}
    (J : X →L[ℝ] L) (hJ : Injective J) (f : Lp L 2 ν) (h : Lp ℝ 2 ν)
    (hr : ∀ᵐ t ∂ν, ∃ a : X, J a = f t ∧ ‖a‖ ≤ h t) :
    ∃ w : Lp X 2 ν, J.compLpL 2 ν w = f ∧ ‖w‖ ≤ ‖h‖ := by
  let e := J.continuous.measurableEmbedding hJ
  let w := fun t => e.invFun (f t)
  have hm : AEStronglyMeasurable w ν := by
    have hme := e.measurable_invFun.comp_aemeasurable
      (Lp.aestronglyMeasurable f).aemeasurable
    exact hme.aestronglyMeasurable
  have hw : ∀ᵐ t ∂ν, J (w t) = f t ∧ ‖w t‖ ≤ h t := by
    filter_upwards [hr] with t ht
    obtain ⟨a, ha, hn⟩ := ht
    have he : w t = a := by
      dsimp only [w]
      rw [← ha]
      exact e.leftInverse_invFun a
    rw [he]
    exact ⟨ha, hn⟩
  have hmem : MemLp w 2 ν := (Lp.memLp h).mono' hm (hw.mono fun _ ht => ht.2)
  refine ⟨hmem.toLp w, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLpL J (hmem.toLp w),
      hmem.coeFn_toLp, hw] with t ht hw' hwt
    exact ht.trans ((congrArg J hw').trans hwt.1)
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hmem.coeFn_toLp, hw] with t ht hwt
    rw [ht]
    exact hwt.2.trans (le_abs_self _)

omit [I.Boundaryless] in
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

omit [I.Boundaryless] in
private lemma exists_raw_chart_pullback_bound
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : Eucl → ℝ), Measurable f → tsupport f ⊆ O →
      eLpNorm (Chart.chartPullback I α f) 2 (riemannianVolumeMeasure I M g) ≤
        ENNReal.ofReal C * eLpNorm f 2 (volume.restrict O) := by
  let e := toEuclidean (E := E)
  let A : Set E := e ⁻¹' O
  let W := (chartAt H α).source ∩ (extChartAt I α) ⁻¹' A
  let K := e.symm '' closure O
  have hK : IsCompact K := hOc.image e.symm.continuous
  have hKs : K ⊆ (extChartAt I α).target := by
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
  obtain ⟨D, hD⟩ := hK.bddAbove_image
    ((chartDensityOnE_contDiffOn g α).continuousOn.mono hKs)
  let L : ℝ := max D 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right D 1)
  refine ⟨max 1 (L ^ (1 / 2 : ℝ)), le_max_left _ _, ?_⟩
  intro f hfm hfs
  let v := Chart.chartPullback I α f
  have hvm : Measurable v := Chart.measurable_chartPullback α hfm
  let ν := ((modelHaar (E := E)).restrict A).withDensity
    (fun y => ENNReal.ofReal (chartDensityOnE g α y))
  have hvol : (riemannianVolumeMeasure I M g).restrict W =
      ν.map (extChartAt I α).symm := volume_restrict_chart_domain g α hO hOc hOs
  have hinv : AEMeasurable (extChartAt I α).symm ν :=
    ((aemeasurable_extChartAt_symm_restrict_target (I := I) α).mono_measure
      (Measure.restrict_mono hAs le_rfl)).mono_ac (withDensity_absolutelyContinuous _ _)
  have hmap : AEStronglyMeasurable v (ν.map (extChartAt I α).symm) :=
    hvm.aestronglyMeasurable
  have heq : W.indicator v = v := by
    funext x
    by_cases hxW : x ∈ W
    · exact Set.indicator_of_mem hxW v
    · rw [Set.indicator_of_notMem hxW]
      symm
      change Chart.chartPullback I α f x = 0
      by_cases hxs : x ∈ (chartAt H α).source
      · rw [Chart.chartPullback_apply_of_mem α f hxs]
        exact image_eq_zero_of_notMem_tsupport fun hx => hxW ⟨hxs, hfs hx⟩
      · exact Chart.chartPullback_apply_of_notMem α f hxs
  have hν : ν ≤ ENNReal.ofReal L • (modelHaar (E := E)).restrict A := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hA] with y hy
    apply ENNReal.ofReal_le_ofReal
    exact (hD ⟨y, ⟨e y, subset_closure hy, e.symm_apply_apply y⟩, rfl⟩).trans
      (le_max_left D 1)
  have hcoord : eLpNorm (v ∘ (extChartAt I α).symm) 2
      ((modelHaar (E := E)).restrict A) = eLpNorm f 2 (volume.restrict O) := by
    have heqf : v ∘ (extChartAt I α).symm =ᵐ[(modelHaar (E := E)).restrict A] f ∘ e := by
      filter_upwards [ae_restrict_mem hA] with y hy
      have hyt := hAs hy
      have hxs : (extChartAt I α).symm y ∈ (chartAt H α).source := by
        simpa only [extChartAt_source] using (extChartAt I α).map_target hyt
      simp only [Function.comp_apply, v, Chart.chartPullback_apply_of_mem α f hxs,
        (extChartAt I α).right_inv hyt, e]
    rw [eLpNorm_congr_ae heqf]
    exact eLpNorm_comp_measurePreserving hfm.aestronglyMeasurable
      ((show MeasurePreserving e (modelHaar (E := E)) volume from
        ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume⟩).restrict_preimage
          hO.measurableSet)
  calc
    eLpNorm v 2 (riemannianVolumeMeasure I M g) =
        eLpNorm v 2 ((riemannianVolumeMeasure I M g).restrict W) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hW, heq]
    _ = eLpNorm (v ∘ (extChartAt I α).symm) 2 ν := by
      rw [hvol, eLpNorm_map_measure hmap hinv]
    _ ≤ (ENNReal.ofReal L) ^ (1 / (2 : ℝ≥0∞)).toReal *
        eLpNorm (v ∘ (extChartAt I α).symm) 2 ((modelHaar (E := E)).restrict A) :=
      eLpNorm_le_of_measure_le_smul hν
    _ ≤ _ := by
      rw [hcoord]
      apply mul_le_mul_of_nonneg_right ?_ zero_le
      norm_num only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      rw [ENNReal.ofReal_rpow_of_pos hL]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

omit [I.Boundaryless] in
private lemma raw_chart_pullback_congr
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {f h : Eucl → ℝ} (hfs : tsupport f ⊆ O) (hhs : tsupport h ⊆ O)
    (he : f =ᵐ[volume.restrict O] h) :
    Chart.chartPullback I α f =ᵐ[riemannianVolumeMeasure I M g]
      Chart.chartPullback I α h := by
  let W := (chartAt H α).source ∩ (fun x : M => toEuclidean (extChartAt I α x)) ⁻¹' O
  have hW : IsOpen W := by
    have hc : ContinuousOn (fun x : M => toEuclidean (extChartAt I α x))
        (chartAt H α).source := by
      simpa only [extChartAt_source, Function.comp_def] using
        (toEuclidean (E := E)).continuous.comp_continuousOn (continuousOn_extChartAt (I := I) α)
    exact hc.isOpen_inter_preimage (chartAt H α).open_source hO
  have hlocal : ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict W,
      Chart.chartPullback I α f x = Chart.chartPullback I α h x := by
    apply ae_on_chart_of_ae_inverse g α hO.measurableSet hOc hOs hW.measurableSet
      (by simpa only [extChartAt_source] using (inter_subset_left : W ⊆ _))
      (fun _ hx => hx.2)
    filter_upwards [he, ae_restrict_mem hO.measurableSet] with z hz hzo
    have hzt : (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target := by
      obtain ⟨y, hy, rfl⟩ := hOs (subset_closure hzo)
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy
    have hxs : (extChartAt I α).symm ((toEuclidean (E := E)).symm z) ∈
        (chartAt H α).source := by
      simpa only [extChartAt_source] using (extChartAt I α).map_target hzt
    simpa only [Chart.chartPullback_apply_of_mem α f hxs,
      Chart.chartPullback_apply_of_mem α h hxs, (extChartAt I α).right_inv hzt,
      ContinuousLinearEquiv.apply_symm_apply] using hz
  filter_upwards [(ae_restrict_iff' hW.measurableSet).mp hlocal] with x hx
  by_cases hxW : x ∈ W
  · exact hx hxW
  · by_cases hxs : x ∈ (chartAt H α).source
    · rw [Chart.chartPullback_apply_of_mem α f hxs, Chart.chartPullback_apply_of_mem α h hxs]
      rw [image_eq_zero_of_notMem_tsupport (fun hz => hxW ⟨hxs, hfs hz⟩),
        image_eq_zero_of_notMem_tsupport (fun hz => hxW ⟨hxs, hhs hz⟩)]
    · rw [Chart.chartPullback_apply_of_notMem α f hxs,
        Chart.chartPullback_apply_of_notMem α h hxs]

omit [I.Boundaryless] in
private lemma exists_local_scalar_pullback
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {χ : Eucl → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ O) :
    ∃ J : Lp ℝ 2 (volume.restrict O) →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g),
      ∀ f, (J f : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
        Chart.chartPullback I α (fun y => χ y * f y) := by
  obtain ⟨C, hC⟩ := hχc.exists_bound_of_continuous hχ
  obtain ⟨D, hD, hb⟩ := exists_raw_chart_pullback_bound g α hO hOc hOs
  have hχf (f : Lp ℝ 2 (volume.restrict O)) :
      MemLp (fun y => χ y * f y) 2 (volume.restrict O) := by
    exact (Lp.memLp f).of_le_mul (c := C)
      (hχ.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        simpa only [norm_mul] using mul_le_mul_of_nonneg_right (hC y) (norm_nonneg (f y)))
  have hm (f : Lp ℝ 2 (volume.restrict O)) :
      MemLp (Chart.chartPullback I α (fun y => χ y * f y)) 2
        (riemannianVolumeMeasure I M g) := by
    exact (hb _ (hχ.measurable.mul (Lp.stronglyMeasurable f).measurable)
      ((tsupport_mul_subset_left (f := χ) (g := f)).trans hχs)).trans_lt
        (ENNReal.mul_lt_top (by simp) (hχf f))
  let F : Lp ℝ 2 (volume.restrict O) → Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    fun f => (hm f).toLp _
  have hF (f) : (F f : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      Chart.chartPullback I α (fun y => χ y * f y) := (hm f).coeFn_toLp
  have hc (f h : Eucl → ℝ) (he : f =ᵐ[volume.restrict O] h) :
      Chart.chartPullback I α (fun y => χ y * f y) =ᵐ[riemannianVolumeMeasure I M g]
        Chart.chartPullback I α (fun y => χ y * h y) :=
    raw_chart_pullback_congr g α hO hOc hOs
      ((tsupport_mul_subset_left (f := χ) (g := f)).trans hχs)
      ((tsupport_mul_subset_left (f := χ) (g := h)).trans hχs)
      (he.mono fun y hy => congrArg (fun z : ℝ => χ y * z) hy)
  let J : Lp ℝ 2 (volume.restrict O) →ₗ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    { toFun := F
      map_add' := by
        intro f h
        apply Lp.ext
        filter_upwards [hF (f+h), hF f, hF h, Lp.coeFn_add (F f) (F h),
          hc _ _ (Lp.coeFn_add f h)] with x hsum hf hh hcoe hraw
        rw [hsum, hcoe, Pi.add_apply, hf, hh, hraw]
        rw [show (fun y => χ y * ((f : Eucl → ℝ) + h) y) =
          (fun y => χ y * f y + χ y * h y) by funext y; simp; ring,
          Chart.chartPullback_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hF (c • f), hF f, Lp.coeFn_smul c (F f),
          hc _ _ (Lp.coeFn_smul c f)] with x hcf hf hcoe hraw
        change (F (c • f) : M → ℝ) x = (c • F f : Lp ℝ 2 _) x
        rw [hcf, hcoe, Pi.smul_apply, hf, hraw]
        change Chart.chartPullback I α (fun y => χ y * (c * f y)) x =
          c * Chart.chartPullback I α (fun y => χ y * f y) x
        rw [show (fun y => χ y * (c * f y)) =
          (fun y => c * (χ y * f y)) by funext y; ring, Chart.chartPullback_const_smul] }
  have hn (f : Lp ℝ 2 (volume.restrict O)) : ‖J f‖ ≤ D * max C 0 * ‖f‖ := by
    have hbound := hb _ (hχ.measurable.mul (Lp.stronglyMeasurable f).measurable)
      ((tsupport_mul_subset_left (f := χ) (g := f)).trans hχs)
    have hmul : eLpNorm (fun y => χ y * f y) 2 (volume.restrict O) ≤
        ENNReal.ofReal (max C 0) * eLpNorm f 2 (volume.restrict O) := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hχf f).aestronglyMeasurable
      filter_upwards [] with y
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC y).trans (le_max_left _ _)) (norm_nonneg _)
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) (Lp.memLp f).ne))
      (hbound.trans (mul_le_mul' le_rfl hmul))
    change ‖(hm f).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hD),
      ENNReal.toReal_ofReal (le_max_right C 0), Lp.norm_def, mul_assoc, Pi.mul_def] using hr
  exact ⟨J.mkContinuous (D * max C 0) hn, hF⟩

private def lpNormCurve {Y X : Type*} [MeasurableSpace Y] [NormedAddCommGroup X]
    {ν : Measure Y} (f : Lp X 2 ν) : Lp ℝ 2 ν :=
  (Lp.memLp f).norm.toLp (fun t => ‖f t‖)

private lemma lpNormCurve_coeFn {Y X : Type*} [MeasurableSpace Y] [NormedAddCommGroup X]
    {ν : Measure Y} (f : Lp X 2 ν) : lpNormCurve f =ᵐ[ν] fun t => ‖f t‖ :=
  (Lp.memLp f).norm.coeFn_toLp

private lemma lpNormCurve_norm {Y X : Type*} [MeasurableSpace Y] [NormedAddCommGroup X]
    {ν : Measure Y} (f : Lp X 2 ν) : ‖lpNormCurve f‖ = ‖f‖ := by
  rw [lpNormCurve, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f), Lp.norm_def]

omit [FiniteDimensional ℝ E] in
private lemma coordinate_first_order_norm {O : Set Eucl} (hO : IsOpen O)
    (f : Lp ℝ 2 (volume.restrict O)) (W : Fin (Module.finrank ℝ E) →
      Lp ℝ 2 (volume.restrict O))
    (hw : ∀ i, DeGiorgi.HasWeakPartialDeriv i (W i) f O) :
    MemWkp 1 2 f O ∧ (iteratedWeakSobolevNorm 1 2 f O).toReal = ‖f‖ + ∑ i, ‖W i‖ := by
  have hf : MemWkp 1 2 f O := MemWkp.one_iff_memW1p.mpr
    ⟨Lp.memLp f, fun i => ⟨W i, Lp.memLp _, hw i⟩⟩
  refine ⟨hf, ?_⟩
  have hpart (i) : chosenWeakPartialOrZero 2 i f O =ᵐ[volume.restrict O] W i :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq hO
      (chosenWeakPartialOrZero_isWeakPartial_of_mem hf.memW1p i) (hw i)
      ((chosenWeakPartialOrZero_memLp_of_mem hf.memW1p i).locallyIntegrable (by norm_num))
      ((Lp.memLp _).locallyIntegrable (by norm_num))
  rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial 0 2 O f]
  simp only [wkpNorm_zero, eLpNorm_congr_ae (hpart _)]
  rw [ENNReal.toReal_add (Lp.memLp f).ne
    (ENNReal.sum_ne_top.mpr fun i _ => (Lp.memLp (W i)).ne),
    ENNReal.toReal_sum (fun i _ => (Lp.memLp (W i)).ne)]
  rfl

private lemma exists_native_cutoff_spatial_lift
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {χ : Eucl → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ J : Lp ℝ 2 (volume.restrict O) →L[ℝ]
        Lp ℝ 2 (riemannianVolumeMeasure I M g),
      (∀ f, (J f : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
        Chart.chartPullback I α (fun y => χ y * f y)) ∧
      ∀ (f : Lp ℝ 2 (volume.restrict O)) (W : Fin (Module.finrank ℝ E) →
          Lp ℝ 2 (volume.restrict O)),
        (∀ i, DeGiorgi.HasWeakPartialDeriv i (W i) f O) →
        ∃ a : TensorH1Compl g 0 0, scalarH1ToL2 g a = J f ∧
          ‖a‖ ≤ C * (‖f‖ + ∑ i, ‖W i‖) := by
  classical
  obtain ⟨C₀, hC₀, hlift⟩ := exists_chartPullback_native g α hO hOc hOs
  obtain ⟨K, hK, hk⟩ := exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport hχ hχc 1
  have hk' : ∀ j ≤ 1, ∀ y ∈ O, ‖iteratedFDeriv ℝ j χ y‖ ≤ K :=
    fun j hj y _ => hk y j hj
  obtain ⟨Cχ, hCχ, hmult⟩ := wkpNorm_smul_smooth_bounded_le_one
    1 le_rfl (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hO hχ hK hk'
  obtain ⟨J, hJ⟩ := exists_local_scalar_pullback g α hO hOc hOs hχ.continuous hχc hχs
  let C := C₀ * Cχ
  have hC : 0 ≤ C := mul_nonneg hC₀ hCχ.le
  refine ⟨C, hC, J, hJ, ?_⟩
  intro f W hweak
  obtain ⟨hP, hPn⟩ := coordinate_first_order_norm hO f W hweak
  have hprod : MemWkp 1 2 (fun y => χ y * f y) O :=
    MemWkp.smul_smooth_bounded 1 (by norm_num) hO hχ hk' hP
  obtain ⟨a, ha, hn⟩ := hlift _ hprod
    ((tsupport_mul_subset_left (f := χ) (g := f)).trans hχs)
  have hmul := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wkpNorm_lt_top_of_memWkp hP).ne)
    (hmult hP)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCχ.le, hPn] at hmul
  refine ⟨a, Lp.ext (ha.trans (hJ f).symm), ?_⟩
  exact hn.trans ((mul_le_mul_of_nonneg_left hmul hC₀).trans_eq (mul_assoc _ _ _).symm)


private lemma exists_native_cutoff_time_lift
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {χ : Eucl → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
      (P : Lp (Lp ℝ 2 (volume.restrict O)) 2 ν)
      (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 (ν.prod (volume.restrict O))),
      (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
        (fun y => D i (t, y)) (P t) O) →
      ∃ w : Lp (TensorH1Compl g 0 0) 2 ν,
        (∀ᵐ t ∂ν, (scalarH1ToL2 g (w t) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
          Chart.chartPullback I α (fun y => χ y * P t y)) ∧
        ‖w‖ ≤ C * (‖P‖ + ∑ i, ‖D i‖) := by
  classical
  obtain ⟨C, hC, J, hJ, hlift⟩ := exists_native_cutoff_spatial_lift g α hO hOc hOs hχ hχc hχs
  refine ⟨C, hC, ?_⟩
  intro Y _ ν _ P D hD
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (volume.restrict O)) := Lp.SecondCountableTopology
  let Dc := fun i => Lp.curry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (D i)
  let z : Lp ℝ 2 ν := lpNormCurve P + ∑ i, lpNormCurve (Dc i)
  have hz : z =ᵐ[ν] fun t => ‖P t‖ + ∑ i, ‖Dc i t‖ := by
    filter_upwards [Lp.coeFn_add (lpNormCurve P) (∑ i, lpNormCurve (Dc i)),
      lpNormCurve_coeFn P, Lp.coeFn_fun_finsetSum Finset.univ (fun i => lpNormCurve (Dc i)),
      ae_all_iff.mpr (fun i => lpNormCurve_coeFn (Dc i))] with t ht hp hs hd
    simp only [z, ht, Pi.add_apply, hp, hs, hd]
  have hzn : ‖z‖ ≤ ‖P‖ + ∑ i, ‖D i‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact le_of_eq (lpNormCurve_norm P)
    · refine (norm_sum_le _ _).trans_eq ?_
      simp only [lpNormCurve_norm, Dc, LinearIsometryEquiv.norm_map]
  let f := J.compLpL 2 ν P
  have hfl : ∀ᵐ t ∂ν, f t = J (P t) := ContinuousLinearMap.coeFn_compLpL J P
  have hr : ∀ᵐ t ∂ν, ∃ a : TensorH1Compl g 0 0,
      scalarH1ToL2 g a = f t ∧ ‖a‖ ≤ (C • z : Lp ℝ 2 ν) t := by
    filter_upwards [hfl, hz, Lp.coeFn_smul C z, ae_all_iff.mpr hD,
      ae_all_iff.mpr (fun i => Lp.curry_coeFn (𝕜 := ℝ) (by norm_num) (D i))]
      with t hft hzt hct hdt hdc
    have hweak (i) : DeGiorgi.HasWeakPartialDeriv i (Dc i t) (P t) O :=
      (hdt i).congr_ae EventuallyEq.rfl (hdc i).symm
    obtain ⟨a, ha, hn⟩ := hlift (P t) (fun i => Dc i t) hweak
    refine ⟨a, ha.trans hft.symm, ?_⟩
    rw [hct, Pi.smul_apply, smul_eq_mul, hzt]
    exact hn
  obtain ⟨w, hw, hwn⟩ := exists_measurable_native_lift
    (scalarH1ToL2 g) (scalarH1ToL2_injective g) f (C • z) hr
  refine ⟨w, ?_, ?_⟩
  · have hwe := ContinuousLinearMap.coeFn_compLpL (scalarH1ToL2 g) w
    rw [hw] at hwe
    filter_upwards [hwe, hfl] with t ht hft
    rw [← ht, hft]
    exact hJ (P t)
  · exact hwn.trans ((le_of_eq (norm_smul C z)).trans (by
      rw [Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_left hzn hC))

private lemma memLp_top_ae_norm_bound {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {f : Z → ℝ} (hf : MemLp f ∞ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ∞ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := f)] with x hx
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
  simpa only [enorm_eq_nnnorm, ENNReal.coe_toReal, coe_nnnorm] using
    ENNReal.toReal_mono hf.ne hx

private lemma norm_commutator_source {Z ι : Type*} [MeasurableSpace Z] [Fintype ι]
    {μ : Measure Z} {a b : ι → Z → ℝ} {c d : Z → ℝ}
    (ha : ∀ i, MemLp (a i) ∞ μ) (hb : ∀ i, MemLp (b i) ∞ μ)
    (hc : MemLp c ∞ μ) (hd : MemLp d ∞ μ)
    (F U R : Lp ℝ 2 μ) (V J : ι → Lp ℝ 2 μ) (S : Lp ℝ 2 μ)
    (hS : S =ᵐ[μ] fun x => F x + (∑ i, (a i x * J i x + b i x * V i x)) -
      (c x * R x + d x * U x)) :
    ‖S‖ ≤ ‖F‖ + (∑ i, ((eLpNorm (a i) ∞ μ).toReal * ‖J i‖ +
      (eLpNorm (b i) ∞ μ).toReal * ‖V i‖)) +
      (eLpNorm c ∞ μ).toReal * ‖R‖ + (eLpNorm d ∞ μ).toReal * ‖U‖ := by
  classical
  let coeff : Option ((ι × Bool) ⊕ Bool) → Z → ℝ
    | none => fun _ => 1
    | some (.inl (i, false)) => a i
    | some (.inl (i, true)) => b i
    | some (.inr false) => fun x => -c x
    | some (.inr true) => fun x => -d x
  let data : Option ((ι × Bool) ⊕ Bool) → Lp ℝ 2 μ
    | none => F
    | some (.inl (i, false)) => J i
    | some (.inl (i, true)) => V i
    | some (.inr false) => R
    | some (.inr true) => U
  have hcoeff (k : Option ((ι × Bool) ⊕ Bool)) : MemLp (coeff k) ∞ μ := by
    rcases k with _ | (⟨i, b⟩ | b)
    · exact memLp_top_const _
    · cases b
      · exact ha i
      · exact hb i
    · cases b
      · exact hc.neg
      · exact hd.neg
  let bound : Option ((ι × Bool) ⊕ Bool) → ℝ
    | none => 1
    | some (.inl (i, false)) => (eLpNorm (a i) ∞ μ).toReal
    | some (.inl (i, true)) => (eLpNorm (b i) ∞ μ).toReal
    | some (.inr false) => (eLpNorm (c) ∞ μ).toReal
    | some (.inr true) => (eLpNorm (d) ∞ μ).toReal
  have hbound (k : Option ((ι × Bool) ⊕ Bool)) : ∀ᵐ x ∂μ, ‖coeff k x‖ ≤ bound k := by
    rcases k with _ | (⟨i, b⟩ | b)
    · exact Eventually.of_forall fun x => by simp [coeff, bound]
    · cases b
      · exact memLp_top_ae_norm_bound (ha i)
      · exact memLp_top_ae_norm_bound (hb i)
    · cases b
      · simpa only [coeff, bound, norm_neg] using memLp_top_ae_norm_bound hc
      · simpa only [coeff, bound, norm_neg] using memLp_top_ae_norm_bound hd
  have hs : S =ᵐ[μ] fun x => ∑ k, coeff k x * data k x := by
    filter_upwards [hS] with x hx
    rw [hx]
    simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_bool, coeff, data, one_mul, Finset.sum_add_distrib]
    ring
  have hn := norm_varying_coefficient_sum_le coeff hcoeff bound hbound data S hs
  simpa only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_bool, bound, data, one_mul, add_assoc, add_comm, add_left_comm] using hn


private lemma differentiated_divergence_source
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {μ : Measure Z} {Ω : Set Z} [IsLocallyFiniteMeasure μ]
    {ι : Type*} [Fintype ι] (hΩ : IsOpen Ω)
    {U W R ρ F DF : Z → ℝ} {V H J A : ι → Z → ℝ} (v w : Z) (e : ι → Z)
    (hU : MemLp U 2 μ) (hW : LocallyIntegrable W μ)
    (hR : MemLp R 2 μ) (hDF : MemLp DF 2 μ)
    (hV : ∀ i, MemLp (V i) 2 μ)
    (hH : ∀ i, LocallyIntegrable (H i) μ)
    (hJ : ∀ i, MemLp (J i) 2 μ)
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ Ω)
    (hA : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (A i) Ω)
    (hDA : ∀ i, MemLp (fun x => fderiv ℝ (A i) x v) ∞ μ)
    (hDDA : ∀ i, MemLp (fun x =>
      fderiv ℝ (fun y => fderiv ℝ (A i) y v) x (e i)) ∞ μ)
    (hDρ : MemLp (fun x => fderiv ℝ ρ x v) ∞ μ)
    (hTDρ : MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ ρ y v) x w) ∞ μ)
    (hspace : ∀ ψ : Z → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → (∫ x, U x * fderiv ℝ ψ x v ∂μ) = -∫ x, W x * ψ x ∂μ)
    (htime : ∀ ψ : Z → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → (∫ x, U x * fderiv ℝ ψ x w ∂μ) = -∫ x, R x * ψ x ∂μ)
    (hflux : ∀ i, ∀ ψ : Z → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ x, V i x * fderiv ℝ ψ x v ∂μ) = -∫ x, H i x * ψ x ∂μ)
    (hdiv : ∀ i, ∀ ψ : Z → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ x, V i x * fderiv ℝ ψ x (e i) ∂μ) = -∫ x, J i x * ψ x ∂μ)
    (hsource : ∀ ψ : Z → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → (∫ x, F x * fderiv ℝ ψ x v ∂μ) = -∫ x, DF x * ψ x ∂μ)
    (hbase : ∀ ψ : Z → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → (∫ x, ρ x * U x * fderiv ℝ ψ x w ∂μ) =
        (∑ i, ∫ x, A i x * V i x * fderiv ℝ ψ x (e i) ∂μ) -
          ∫ x, F x * ψ x ∂μ) :
    ∃ S : Lp ℝ 2 μ,
      (S =ᵐ[μ] fun x => DF x +
        (∑ i, (fderiv ℝ (A i) x v * J i x +
          fderiv ℝ (fun y => fderiv ℝ (A i) y v) x (e i) * V i x)) -
        (fderiv ℝ ρ x v * R x +
          fderiv ℝ (fun y => fderiv ℝ ρ y v) x w * U x)) ∧
      (‖S‖ ≤ ‖hDF.toLp DF‖ +
        (∑ i, ((eLpNorm (fun x => fderiv ℝ (A i) x v) ∞ μ).toReal *
          ‖(hJ i).toLp (J i)‖ +
          (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (A i) y v) x (e i)) ∞ μ).toReal *
          ‖(hV i).toLp (V i)‖)) +
        (eLpNorm (fun x => fderiv ℝ ρ x v) ∞ μ).toReal * ‖hR.toLp R‖ +
        (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ ρ y v) x w) ∞ μ).toReal *
          ‖hU.toLp U‖) ∧
      ∀ φ : Z → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ x, ρ x * W x * fderiv ℝ φ x w ∂μ) =
          (∑ i, ∫ x, A i x * H i x * fderiv ℝ φ x (e i) ∂μ) -
            ∫ x, S x * φ x ∂μ := by
  classical
  obtain ⟨S, hS, hweak⟩ := exists_lp_weak_deriv_weighted_divergence
    Finset.univ hΩ (by norm_num : (1 : ℝ≥0∞) ≤ 2) v w e hU hW hR hDF
    (fun i _ => hV i) (fun i _ => hH i) (fun i _ => hJ i) hρ
    (fun i _ => hA i) (fun i _ => hDA i) (fun i _ => hDDA i) hDρ hTDρ
    hspace htime (fun i _ => hflux i) (fun i _ => hdiv i) hsource
    hbase
  refine ⟨S, hS, ?_, hweak⟩
  apply norm_commutator_source hDA hDDA hDρ hTDρ
    (hDF.toLp DF) (hU.toLp U) (hR.toLp R)
    (fun i => (hV i).toLp (V i)) (fun i => (hJ i).toLp (J i)) S
  filter_upwards [hS, hDF.coeFn_toLp, hR.coeFn_toLp, hU.coeFn_toLp,
    ae_all_iff.mpr (fun i => (hV i).coeFn_toLp),
    ae_all_iff.mpr (fun i => (hJ i).coeFn_toLp)] with x hx hdf hr hu hv hj
  simp only [hdf, hr, hu, hv, hj]
  exact hx

omit [FiniteDimensional ℝ E] in
private lemma exists_mixed_of_spatial_bootstrap
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {O : Set Eucl} (hO : IsOpen O)
    {T : Set ℝ}
    (U Dt Hsrc : Lp ℝ 2 (μ.prod (volume.restrict O)))
    (DU DH : Fin (Module.finrank ℝ E) → Lp ℝ 2 (μ.prod (volume.restrict O)))
    (Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Lp ℝ 2 (μ.prod (volume.restrict O)))
    (Third : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → Lp ℝ 2 (μ.prod (volume.restrict O)))
    (B : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (b : Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (hB : ∀ i j, MemLp (B i j) ∞ (μ.prod (volume.restrict O)))
    (hb : ∀ i, MemLp (b i) ∞ (μ.prod (volume.restrict O)))
    (hDB : ∀ i j k, MemLp (fun p => fderiv ℝ (fun y => B i j (p.1, y)) p.2
      (EuclideanSpace.single k 1)) ∞ (μ.prod (volume.restrict O)))
    (hDb : ∀ i k, MemLp (fun p => fderiv ℝ (fun y => b i (p.1, y)) p.2
      (EuclideanSpace.single k 1)) ∞ (μ.prod (volume.restrict O)))
    (hBs : ∀ i j, ∀ᵐ t ∂μ, ContDiffOn ℝ ∞ (fun y => B i j (t, y)) O)
    (hbs : ∀ i, ∀ᵐ t ∂μ, ContDiffOn ℝ ∞ (fun y => b i (t, y)) O)
    (hU : ∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun y => DU i (t, y)) (fun y => U (t, y)) O)
    (hHess : ∀ i j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
      (fun y => Hess i j (t, y)) (fun y => DU i (t, y)) O)
    (hThird : ∀ i j k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun y => Third i j k (t, y)) (fun y => Hess i j (t, y)) O)
    (hHsrc : ∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun y => DH k (t, y)) (fun y => Hsrc (t, y)) O)
    (hDt : Dt =ᵐ[μ.prod (volume.restrict O)] fun p =>
      (∑ i, ∑ j, B i j p * Hess i j p) + (∑ i, b i p * DU i p) + Hsrc p)
    (htime : ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ T ×ˢ O →
      (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ.prod (volume.restrict O)) =
        -∫ p, Dt p * φ p ∂μ.prod (volume.restrict O)) :
    ∃ Mixed : Fin (Module.finrank ℝ E) → Lp ℝ 2 (μ.prod (volume.restrict O)),
      (∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
        (fun y => Mixed k (t, y)) (fun y => Dt (t, y)) O) ∧
      (∀ k, Mixed k =ᵐ[μ.prod (volume.restrict O)] fun p =>
        (∑ i, ∑ j, (B i j p * Third i j k p +
          fderiv ℝ (fun y => B i j (p.1, y)) p.2 (EuclideanSpace.single k 1) * Hess i j p)) +
        (∑ i, (b i p * Hess i k p +
          fderiv ℝ (fun y => b i (p.1, y)) p.2 (EuclideanSpace.single k 1) * DU i p)) + DH k p) ∧
      (∀ᵐ t ∂μ, MemWkp 3 2 (fun y => U (t, y)) O) ∧
      ∀ k (φ : ℝ × Eucl → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ T ×ˢ O →
        Integrable (fun p => DU k p * fderiv ℝ φ p (1, 0)) (μ.prod (volume.restrict O)) ∧
        Integrable (fun p => Mixed k p * φ p) (μ.prod (volume.restrict O)) ∧
        (∫ p, DU k p * fderiv ℝ φ p (1, 0) ∂μ.prod (volume.restrict O)) =
          -∫ p, Mixed k p * φ p ∂μ.prod (volume.restrict O) := by
  classical
  let A : Option ((Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) ⊕
      Fin (Module.finrank ℝ E)) → ℝ × Eucl → ℝ
    | none => fun _ => 1
    | some (.inl (i, j)) => B i j
    | some (.inr i) => b i
  let Y : Option ((Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) ⊕
      Fin (Module.finrank ℝ E)) → Lp ℝ 2 (μ.prod (volume.restrict O))
    | none => Hsrc
    | some (.inl (i, j)) => Hess i j
    | some (.inr i) => DU i
  let DY : Option ((Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) ⊕
      Fin (Module.finrank ℝ E)) → Fin (Module.finrank ℝ E) →
      Lp ℝ 2 (μ.prod (volume.restrict O))
    | none => DH
    | some (.inl (i, j)) => Third i j
    | some (.inr i) => Hess i
  have hA (l) : MemLp (A l) ∞ (μ.prod (volume.restrict O)) := by
    rcases l with _ | (⟨i, j⟩ | i)
    · exact memLp_top_const 1
    · exact hB i j
    · exact hb i
  have hDA (l k) : MemLp (fun p => fderiv ℝ (fun y => A l (p.1, y)) p.2
      (EuclideanSpace.single k 1)) ∞ (μ.prod (volume.restrict O)) := by
    rcases l with _ | (⟨i, j⟩ | i)
    · simpa only [A, fderiv_fun_const, Pi.zero_apply, zero_apply] using
        (MemLp.zero' : MemLp (fun _ : ℝ × Eucl => (0 : ℝ)) ∞
          (μ.prod (volume.restrict O)))
    · exact hDB i j k
    · exact hDb i k
  have hAs (l) : ∀ᵐ t ∂μ, ContDiffOn ℝ ∞ (fun y => A l (t, y)) O := by
    rcases l with _ | (⟨i, j⟩ | i)
    · exact Eventually.of_forall fun t => contDiffOn_const
    · exact hBs i j
    · exact hbs i
  have hY (l k) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun y => DY l k (t, y)) (fun y => Y l (t, y)) O := by
    rcases l with _ | (⟨i, j⟩ | i)
    · exact hHsrc k
    · exact hThird i j k
    · exact hHess i k
  have heq : Dt =ᵐ[μ.prod (volume.restrict O)] fun p => ∑ l, A l p * Y l p := by
    filter_upwards [hDt] with p hp
    rw [hp]
    simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
      A, Y, one_mul]
    ring
  obtain ⟨Mixed, hMixed, hformula, _, _⟩ :=
    exists_lp_spatial_weak_partials_of_ae_eq_finite_sum hO Dt Y DY A hA hDA hAs hY heq
  have hH1 (i j) := ae_memWkp_one_and_memLp_wkpNorm_of_weak_partials hO
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (Lp.memLp (Hess i j)) (fun k => Lp.memLp (Third i j k)) (hThird i j)
  have hDU2 (i) := ae_memWkp_succ_and_memLp_wkpNorm_of_weak_partials hO
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (Lp.memLp (DU i)) (fun j => (hH1 i j).1) (fun j => (hH1 i j).2) (hHess i)
  have hU3 := ae_memWkp_succ_and_memLp_wkpNorm_of_weak_partials hO
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (Lp.memLp U) (fun i => (hDU2 i).1) (fun i => (hDU2 i).2) hU
  refine ⟨Mixed, hMixed, ?_, hU3.1, ?_⟩
  · intro k
    filter_upwards [hformula k] with p hp
    rw [hp]
    simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
      A, Y, DY, fderiv_fun_const, Pi.zero_apply, zero_apply, one_mul, zero_mul, add_zero]
    ring
  · intro k φ hφ hφc hφs
    refine ⟨(Lp.memLp (DU k)).locallyIntegrable (by norm_num)
      |>.integrable_smul_right_of_hasCompactSupport
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hφc.fderiv_apply ℝ (1, 0)),
      (Lp.memLp (Mixed k)).locallyIntegrable (by norm_num)
        |>.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc, ?_⟩
    exact integral_fderiv_prod_left_eq_neg_of_weak_partials 1 k
      ((Lp.memLp U).locallyIntegrable (by norm_num))
      ((Lp.memLp (DU k)).locallyIntegrable (by norm_num))
      ((Lp.memLp Dt).locallyIntegrable (by norm_num))
      ((Lp.memLp (Mixed k)).locallyIntegrable (by norm_num))
      (hU k) (hMixed k) htime hφ hφc hφs

private lemma scalarChartPartial_metric (g h : SmoothRiemannianMetric I M)
    {C : ℝ} (hb : MetricUniformEquivalentOn (univ : Set M) g h C)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (i : Fin (Module.finrank ℝ E)) (a : TensorH1Compl g 0 0) :
    scalarChartPartial h α hO hOc hOs i (scalarH1MetricEquiv g h hb a) =
      scalarChartPartial g α hO hOc hOs i a := by
  refine UniformSpace.Completion.induction_on a
    (isClosed_eq ((scalarChartPartial h α hO hOc hOs i).continuous.comp
      (scalarH1MetricEquiv g h hb).continuous)
      (scalarChartPartial g α hO hOc hOs i).continuous) ?_
  intro S
  change scalarChartPartial h α hO hOc hOs i
    (scalarH1MetricMap g h hb (smoothToTensorH1Compl g 0 0 S)) =
      scalarChartPartial g α hO hOc hOs i (smoothToTensorH1Compl g 0 0 S)
  rw [scalarH1MetricMap_core, scalarChartPartial_apply_core, scalarChartPartial_apply_core]
  apply Lp.ext
  exact (scalarChartPartialCore_coeFn h α hO hOc hOs i (scalarH1MetricCore g h S)).trans
    (by simpa only [scalarH1MetricCore, SmoothCcTensor.scalar0_ofScalar] using
      (scalarChartPartialCore_coeFn g α hO hOc hOs i S).symm)


private lemma chart_gradient_pairing (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a b : TensorH1Compl g 0 0) :
    let W := (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O
    let β := scalarChartPartial g α hO hOc hOs
    let f := fun y => ∑ i, ∑ j, weightedInvGramOnEuclid g α i j y * β i a y * β j b y
    Integrable f (volume.restrict O) ∧
      (∫ x in W, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x)
        ∂riemannianVolumeMeasure I M g) = ∫ y in O, f y := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, hall⟩ :=
    DifferentialGeometry.Tensor.Coordinates.exists_chartMetricVector_riemannianVolume_bounds
      g α hO hOc hOs
  have ht := hall (fun i => scalarChartPartial g α hO hOc hOs i a)
    (fun i => scalarChartPartial g α hO hOc hOs i b)
  have heq : (fun y =>
      ((fun i => scalarChartPartial g α hO hOc hOs i a y) ⬝ᵥ
        (chartInvGramMatrix g α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *ᵥ
          (fun j => scalarChartPartial g α hO hOc hOs j b y))) *
        chartDensity g α ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      (fun y => ∑ i, ∑ j, weightedInvGramOnEuclid g α i j y *
        scalarChartPartial g α hO hOc hOs i a y * scalarChartPartial g α hO hOc hOs j b y) := by
    funext y
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum,
      weightedInvGramOnEuclid, densityOnEuclid, invGramOnEuclid]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨by simpa only [heq] using ht.2.2.2.2.1, ?_⟩
  rw [← heq, ← ht.2.2.2.2.2.1]
  apply integral_congr_ae
  filter_upwards [scalarGlobalGradient_local g a α hO hOc hOs,
    scalarGlobalGradient_local g b α hO hOc hOs] with x ha hb
  change scalarGlobalGradient g a x = _ at ha
  change scalarGlobalGradient g b x = _ at hb
  rw [ha, hb]
  rfl

private lemma native_energy_supported_chart (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a b : TensorH1Compl g 0 0)
    (hz : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) →
        scalarH1ToL2 g a x = 0) :
    scalarMinimalEnergy g a b = ∫ y in O, ∑ i, ∑ j,
      weightedInvGramOnEuclid g α i j y * scalarChartPartial g α hO hOc hOs i a y *
        scalarChartPartial g α hO hOc hOs j b y := by
  let W := (chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O
  have hzero : (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x))
      =ᵐ[riemannianVolumeMeasure I M g]
        W.indicator (fun x => g.inner x (scalarGlobalGradient g a x)
          (scalarGlobalGradient g b x)) := by
    filter_upwards [hz, scalarGlobalGradient_eq_zero_on_zero g a] with x hx hgrad
    by_cases hw : x ∈ W
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw]
      have hga := hgrad (hx hw)
      change scalarGlobalGradient g a x = 0 at hga
      rw [hga, map_zero, zero_apply]
  have hwmeas : MeasurableSet W :=
    (exists_chartMetricVector_riemannianVolume_bounds g α hO hOc hOs).2.1
  have hpair := scalarGlobalGradient_pairing g a b
  calc
    scalarMinimalEnergy g a b = ∫ x, g.inner x (scalarGlobalGradient g a x)
        (scalarGlobalGradient g b x) ∂riemannianVolumeMeasure I M g := by
      change ⟪a, b⟫_ℝ - ⟪scalarH1ToL2 g a, scalarH1ToL2 g b⟫_ℝ = _
      linarith only [hpair.2]
    _ = ∫ x in W, g.inner x (scalarGlobalGradient g a x)
        (scalarGlobalGradient g b x) ∂riemannianVolumeMeasure I M g := by
      rw [integral_congr_ae hzero, integral_indicator hwmeas]
    _ = _ := (chart_gradient_pairing g α hO hOc hOs a b).2

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma chart_pullback_zero_off_domain (α : M) {O : Set Eucl} {f : Eucl → ℝ}
    (hf : tsupport f ⊆ O) (x : M)
    (hx : x ∉ ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O)) :
    Chart.chartPullback I α f x = 0 := by
  by_cases hs : x ∈ (chartAt H α).source
  · rw [Chart.chartPullback_apply_of_mem α f hs]
    exact image_eq_zero_of_notMem_tsupport (fun hh => hx ⟨hs, hf hh⟩)
  · exact Chart.chartPullback_apply_of_notMem α f hs

private lemma restriction_of_native_chart_lift (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) {f : Eucl → ℝ}
    (ha : (scalarH1ToL2 g a : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      Chart.chartPullback I α f) :
    (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g a) : Eucl → ℝ)
      =ᵐ[volume.restrict O] f := by
  filter_upwards [chartRestrictionLp_coeFn g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g a),
    ae_chartInverse_of_ae g α hO.measurableSet hOc hOs ha,
    ae_restrict_mem hO.measurableSet] with y hyr hya hy
  have hyt := hOs (subset_closure hy)
  rw [Chart.chartTargetEuclid_eq_preimage_symm] at hyt
  have hxs := (extChartAt I α).map_target hyt
  rw [extChartAt_source] at hxs
  rw [hyr, hya, Chart.chartPullback_apply_of_mem α f hxs,
    (extChartAt I α).right_inv hyt, ContinuousLinearEquiv.apply_symm_apply]

private lemma native_energy_of_coordinate_lift (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) {f : Eucl → ℝ} (hf : tsupport f ⊆ O)
    (ha : (scalarH1ToL2 g a : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      Chart.chartPullback I α f)
    (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 (volume.restrict O))
    (hD : ∀ i, DeGiorgi.HasWeakPartialDeriv i (D i) f O)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    let b := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g ψ hψ hψc⟩
    let flux := fun y => ∑ i, ∑ j, weightedInvGramOnEuclid g α i j y * D i y *
      fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1)
    Integrable flux (volume.restrict O) ∧ scalarMinimalEnergy g a b = ∫ y in O, flux y := by
  intro b flux
  have hR := restriction_of_native_chart_lift g α hO hOc hOs a ha
  have hpartial (i) : scalarChartPartial g α hO hOc hOs i a = D i :=
    (scalarChartPartial_eq_of_hasWeakPartialDeriv g α hO hOc hOs a i (D i)
      ((hD i).congr_ae hR.symm EventuallyEq.rfl)).symm
  have htest (j) : (scalarChartPartial g α hO hOc hOs j b : Eucl → ℝ)
      =ᵐ[volume.restrict O] fun y => fderiv ℝ (Chart.chartPushedRaw I α ψ) y
        (EuclideanSpace.single j 1) := by
    rw [scalarChartPartial_apply_core]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      scalarChartPartialCore_coeFn g α hO hOc hOs j
        (⟨SmoothCcTensor.ofScalar g ψ hψ hψc⟩ : SmoothCcTensorH1 g 0 0)
  have hflux : (fun y => ∑ i, ∑ j, weightedInvGramOnEuclid g α i j y *
      scalarChartPartial g α hO hOc hOs i a y *
      scalarChartPartial g α hO hOc hOs j b y) =ᵐ[volume.restrict O] flux := by
    filter_upwards [ae_all_iff.mpr htest] with y hy
    simp only [hpartial, hy, flux]
  refine ⟨(chart_gradient_pairing g α hO hOc hOs a b).1.congr hflux, ?_⟩
  have hz : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) →
      scalarH1ToL2 g a x = 0 := by
    filter_upwards [ha] with x hx hn
    exact hx.trans (chart_pullback_zero_off_domain α hf x hn)
  exact (native_energy_supported_chart g α hO hOc hOs a b hz).trans
    (integral_congr_ae hflux)

omit [IsManifold I ∞ M] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma chartPullback_support (α : M) {ψ : Eucl → ℝ} (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Chart.chartTargetEuclid (I := I) α) :
    HasCompactSupport (Chart.chartPullback I α ψ) ∧
      tsupport (Chart.chartPullback I α ψ) ⊆ (chartAt H α).source := by
  let e := toEuclidean (E := E)
  have ht : e.symm '' tsupport ψ ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    have hh := hs hz
    rwa [Chart.chartTargetEuclid_eq_preimage_symm] at hh
  have hk := (hc.image e.symm.continuous).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) α).mono ht)
  have hsup := Chart.tsupport_chartPullback_subset (I := I) α hc hs
  refine ⟨hk.of_isClosed_subset (isClosed_tsupport _) hsup, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hsup hx
  simpa only [extChartAt_source] using (extChartAt I α).map_target (ht hy)

omit [I.Boundaryless] in
private lemma integral_chartPullback (g : SmoothRiemannianMetric I M) (α : M)
    {u : M → ℝ} (hu : Measurable u) {ψ : Eucl → ℝ} (hψ : Measurable ψ)
    (hψc : HasCompactSupport ψ) {O : Set Eucl}
    (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α) (hψs : tsupport ψ ⊆ O) :
    (∫ x, u x * Chart.chartPullback I α ψ x ∂riemannianVolumeMeasure I M g) =
      ∫ y in O, densityOnEuclid g α y *
        u ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * ψ y := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨hpc, hps⟩ := chartPullback_support α hψc (hψs.trans hOs)
  have hf : HasCompactSupport (fun x => u x * Chart.chartPullback I α ψ x) := hpc.mul_left
  have hfs : tsupport (fun x => u x * Chart.chartPullback I α ψ x) ⊆
      (chartAt H α).source := tsupport_mul_subset_right.trans hps
  have hm : Measurable (fun x => u x * Chart.chartPullback I α ψ x) :=
    hu.mul (Chart.measurable_chartPullback α hψ)
  rw [integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
    g α hf hfs hm.aestronglyMeasurable]
  let e := toEuclidean (E := E)
  have he : MeasurePreserving e (modelHaar (E := E)) volume :=
    ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume (E := E)⟩
  have hpoint {y : E} (hy : y ∈ (extChartAt I α).target) :
      Chart.chartPullback I α ψ ((extChartAt I α).symm y) = ψ (e y) := by
    have hh := (extChartAt I α).map_target hy
    rw [extChartAt_source] at hh
    rw [Chart.chartPullback_apply_of_mem α ψ hh, (extChartAt I α).right_inv hy]
  calc
    _ = ∫ y in (extChartAt I α).target,
        chartDensity g α ((extChartAt I α).symm y) * u ((extChartAt I α).symm y) *
          ψ (e y) ∂modelHaar := by
      apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
      intro y hy
      dsimp only
      rw [hpoint hy, mul_assoc]
    _ = ∫ y in e '' (extChartAt I α).target,
        densityOnEuclid g α y * u ((extChartAt I α).symm (e.symm y)) * ψ y := by
      rw [he.setIntegral_image_emb e.toHomeomorph.measurableEmbedding]
      simp only [densityOnEuclid, e, ContinuousLinearEquiv.symm_apply_apply]
    _ = _ := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
        (measurableSet_extChartAt_target (I := I) α)) hOs (fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport (fun hh => hy.2 (hψs hh)), mul_zero])


omit [I.Boundaryless] in
private lemma metric_volume_absolutelyContinuous (g h : SmoothRiemannianMetric I M)
    {C : ℝ} (hb : MetricUniformEquivalentOn (univ : Set M) g h C) :
    (riemannianVolumeMeasure I M h).AbsolutelyContinuous (riemannianVolumeMeasure I M g) := by
  apply Measure.absolutelyContinuous_of_le_smul (c := ENNReal.ofReal
    (Real.sqrt (C ^ Module.finrank ℝ E)))
  exact volumeMeasure_le g h (lt_of_lt_of_le zero_lt_one hb.1)
    (fun x v => (hb.2 x (mem_univ x) v).2)

private lemma transported_energy_of_coordinate_lift
    (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) {f : Eucl → ℝ} (hf : tsupport f ⊆ O)
    (ha : (scalarH1ToL2 g a : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      Chart.chartPullback I α f)
    (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 (volume.restrict O))
    (hD : ∀ i, DeGiorgi.HasWeakPartialDeriv i (D i) f O)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    let b := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g ψ hψ hψc⟩
    let flux := fun y => ∑ i, ∑ j, weightedInvGramOnEuclid h α i j y * D i y *
      fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1)
    Integrable flux (volume.restrict O) ∧
      scalarMinimalEnergy h (scalarH1MetricEquiv g h hb a) (scalarH1MetricEquiv g h hb b) =
        ∫ y in O, flux y := by
  intro b flux
  have haH : (scalarH1ToL2 h (scalarH1MetricEquiv g h hb a) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M h] Chart.chartPullback I α f :=
    (scalarH1MetricEquiv_ae g h hb a).2.trans
      ((metric_volume_absolutelyContinuous g h hb).ae_eq ha)
  have he := native_energy_of_coordinate_lift h α hO hOc hOs
    (scalarH1MetricEquiv g h hb a) hf haH D hD ψ hψ hψc
  dsimp only at he
  rw [show scalarH1MetricEquiv g h hb b = smoothToTensorH1Compl h 0 0
    ⟨SmoothCcTensor.ofScalar h ψ hψ hψc⟩ from scalarH1MetricEquiv_ofScalar g h hb ψ hψ hψc]
  exact he

omit [I.Boundaryless] in
private lemma integral_of_coordinate_representative
    (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (α : M)
    {O : Set Eucl} (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α)
    {u : M → ℝ} {f : Eucl → ℝ} (hf : Measurable f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ O)
    (hu : u =ᵐ[riemannianVolumeMeasure I M g] Chart.chartPullback I α f)
    (ψ : M → ℝ) (hψ : Measurable ψ) :
    (∫ x, u x * ψ x ∂riemannianVolumeMeasure I M h) =
      ∫ y in O, densityOnEuclid h α y * f y *
        ψ ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  calc
    _ = ∫ x, ψ x * Chart.chartPullback I α f x ∂riemannianVolumeMeasure I M h := by
      apply integral_congr_ae
      filter_upwards [(metric_volume_absolutelyContinuous g h hb).ae_eq hu] with x hx
      rw [hx, mul_comm]
    _ = ∫ y in O, densityOnEuclid h α y *
        ψ ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) * f y :=
      integral_chartPullback h α hψ hf hfc hOs hfs
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by ring


private lemma zero_initial_boundary_of_local_weak_deriv
    {a b r : ℝ} (hab : a < b) (har : a < r) (hrb : r ≤ b)
    {p q : ℝ → ℝ} (hp : Integrable p (volume.restrict (Icc a b)))
    (hq : Integrable q (volume.restrict (Icc a b)))
    (hpzero : p =ᵐ[volume.restrict (Icc a r)] 0)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b →
      (∫ t in Ioo a b, deriv φ t * p t) = -∫ t in Ioo a b, φ t * q t) :
    ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η b = 0 →
      Integrable (fun t => deriv η t * p t + η t * q t) (volume.restrict (Icc a b)) ∧
      (∫ t in Icc a b, deriv η t * p t + η t * q t) = 0 := by
  obtain ⟨c, hc⟩ := TimeSobolev.weakDeriv_primitive hab
    (hp.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
    (hq.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) (by
      intro φ hφ hφc hφs
      simpa only [smul_eq_mul] using hweak φ hφ hφc hφs)
  let P : ℝ → ℝ := fun t => c + ∫ s in a..t, q s
  have hpP : p =ᵐ[volume.restrict (Icc a b)] P := by
    simpa only [Measure.restrict_congr_set Ioo_ae_eq_Icc] using hc
  have hqi : IntervalIntegrable q volume a b := by
    rw [intervalIntegrable_iff', uIcc_of_le hab.le]
    exact hq
  have hPac : AbsolutelyContinuousOnInterval P a b :=
    ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hqi.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  have hPc : ContinuousOn P (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hPac.continuousOn
  have hpPr : p =ᵐ[volume.restrict (Icc a r)] P :=
    ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl hrb) le_rfl) hpP
  have hPzero : P =ᵐ[volume.restrict (Icc a r)] 0 := hpPr.symm.trans hpzero
  have hPa : P a = 0 := (Measure.eqOn_Icc_of_ae_eq volume har.ne hPzero
    (hPc.mono (Icc_subset_Icc le_rfl hrb)) continuousOn_const) ⟨le_rfl, har.le⟩
  have hd : ∀ᵐ t ∂volume.restrict (Icc a b), deriv P t = q t := by
    have hh : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [ae_restrict_of_ae hqi.ae_hasDerivAt_integral, hh] with t ht htm
    have htm' : t ∈ uIcc a b := by
      simpa only [uIcc_of_le hab.le] using ⟨htm.1.le, htm.2.le⟩
    exact ((ht htm' a left_mem_uIcc).const_add c).deriv
  intro η hη hηb
  have hηac : AbsolutelyContinuousOnInterval η a b :=
    hη.contDiffOn.absolutelyContinuousOnInterval
  have hpi : Integrable (fun t => deriv η t * p t) (volume.restrict (Icc a b)) :=
    IntegrableOn.continuousOn_mul hη.continuous_deriv_one.continuousOn hp isCompact_Icc
  have hqi' : Integrable (fun t => η t * q t) (volume.restrict (Icc a b)) :=
    IntegrableOn.continuousOn_mul hη.continuous.continuousOn hq isCompact_Icc
  refine ⟨hpi.add hqi', ?_⟩
  calc
    _ = ∫ t in Icc a b, deriv η t * P t + η t * deriv P t := by
      apply integral_congr_ae
      filter_upwards [hpP, hd] with t ht hdt
      rw [ht, hdt]
    _ = ∫ t in a..b, deriv η t * P t + η t * deriv P t := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]
    _ = η b * P b - η a * P a := hηac.integral_deriv_mul_eq_sub hPac
    _ = 0 := by rw [hηb, hPa]; ring


private lemma integrable_local_coefficient_test
    {Z : Type*} [NormedAddCommGroup Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] {μ : Measure Z} {Ω : Set Z}
    (hΩ : IsOpen Ω) {U c φ : Z → ℝ}
    (hU : LocallyIntegrable U μ) (hc : ContinuousOn c Ω)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    Integrable (fun x => c x * U x * φ x) μ := by
  have hcφ : Continuous (fun x => c x * φ x) :=
    (hc.mul hφ.continuousOn).continuous_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs)
  convert hU.integrable_smul_right_of_hasCompactSupport hcφ hφc.mul_left using 1
  ext x
  simp only [smul_eq_mul]
  ring

private lemma cutoff_weighted_weak_equation
    {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [Fintype ι]
    {μ : Measure Z} {Ω : Set Z} (hΩ : IsOpen Ω)
    {W S ρ χ : Z → ℝ} {A H : ι → Z → ℝ} (v : Z) (e : ι → Z)
    (hW : LocallyIntegrable W μ) (hS : LocallyIntegrable S μ)
    (hH : ∀ i, LocallyIntegrable (H i) μ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) Ω)
    (hχ : ContDiff ℝ ∞ χ)
    (hweak : ∀ φ : Z → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω →
      (∫ x, ρ x * W x * fderiv ℝ φ x v ∂μ) =
        (∑ i, ∫ x, A i x * H i x * fderiv ℝ φ x (e i) ∂μ) - ∫ x, S x * φ x ∂μ)
    {φ : Z → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) :
    (∫ x, ρ x * (χ x * W x) * fderiv ℝ φ x v ∂μ) =
      (∑ i, ∫ x, A i x * (χ x * H i x) * fderiv ℝ φ x (e i) ∂μ) -
        ∫ x, (χ x * S x + ρ x * fderiv ℝ χ x v * W x -
          ∑ i, A i x * fderiv ℝ χ x (e i) * H i x) * φ x ∂μ := by
  classical
  have hdc (z : Z) : Continuous (fun x => fderiv ℝ χ x z) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ (z : Z) : Continuous (fun x => fderiv ℝ φ x z) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI (z : Z) : Integrable (fun x => (ρ x * χ x) * W x * fderiv ℝ φ x z) μ :=
    integrable_local_coefficient_test hΩ hW (hρ.continuousOn.mul hχ.continuous.continuousOn)
      (hdφ z) (hφc.fderiv_apply ℝ z) ((tsupport_fderiv_apply_subset ℝ z).trans hφs)
  have hJ : Integrable (fun x => (ρ x * fderiv ℝ χ x v) * W x * φ x) μ :=
    integrable_local_coefficient_test hΩ hW (hρ.continuousOn.mul (hdc v).continuousOn)
      hφ.continuous hφc hφs
  have hF (i) : Integrable (fun x => (A i x * χ x) * H i x *
      fderiv ℝ φ x (e i)) μ :=
    integrable_local_coefficient_test hΩ (hH i)
      ((hA i).continuousOn.mul hχ.continuous.continuousOn)
      (hdφ (e i)) (hφc.fderiv_apply ℝ (e i))
      ((tsupport_fderiv_apply_subset ℝ (e i)).trans hφs)
  have hC (i) : Integrable (fun x => (A i x * fderiv ℝ χ x (e i)) * H i x * φ x) μ :=
    integrable_local_coefficient_test hΩ (hH i)
      ((hA i).continuousOn.mul (hdc (e i)).continuousOn) hφ.continuous hφc hφs
  have hSφ : Integrable (fun x => χ x * S x * φ x) μ :=
    integrable_local_coefficient_test hΩ hS hχ.continuous.continuousOn hφ.continuous hφc hφs
  have hproduct (z x : Z) : fderiv ℝ (fun y => χ y * φ y) x z =
      χ x * fderiv ℝ φ x z + fderiv ℝ χ x z * φ x := by
    rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hleft : (∫ x, ρ x * W x * fderiv ℝ (fun y => χ y * φ y) x v ∂μ) =
      (∫ x, (ρ x * χ x) * W x * fderiv ℝ φ x v ∂μ) +
        ∫ x, (ρ x * fderiv ℝ χ x v) * W x * φ x ∂μ := by
    rw [← integral_add (hI v) hJ]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp only; rw [hproduct]; ring
  have hright (i) :
      (∫ x, A i x * H i x * fderiv ℝ (fun y => χ y * φ y) x (e i) ∂μ) =
        (∫ x, (A i x * χ x) * H i x * fderiv ℝ φ x (e i) ∂μ) +
          ∫ x, (A i x * fderiv ℝ χ x (e i)) * H i x * φ x ∂μ := by
    rw [← integral_add (hF i) (hC i)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp only; rw [hproduct]; ring
  have hsrc : (∫ x, S x * (χ x * φ x) ∂μ) = ∫ x, χ x * S x * φ x ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring
  have hh := hweak (fun x => χ x * φ x) (hχ.mul hφ) hφc.mul_left
    (tsupport_mul_subset_right.trans hφs)
  rw [hleft, hsrc] at hh
  simp_rw [hright] at hh
  rw [Finset.sum_add_distrib] at hh
  have htarget :
      (∫ x, (χ x * S x + ρ x * fderiv ℝ χ x v * W x -
        ∑ i, A i x * fderiv ℝ χ x (e i) * H i x) * φ x ∂μ) =
      (∫ x, χ x * S x * φ x ∂μ) +
        (∫ x, (ρ x * fderiv ℝ χ x v) * W x * φ x ∂μ) -
          ∑ i, ∫ x, (A i x * fderiv ℝ χ x (e i)) * H i x * φ x ∂μ := by
    have hsum : Integrable (fun x => ∑ i, (A i x * fderiv ℝ χ x (e i)) *
        H i x * φ x) μ := by
      simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ (fun i _ => hC i)
    calc
      _ = ∫ x, (χ x * S x * φ x + (ρ x * fderiv ℝ χ x v) * W x * φ x) -
          (∑ i, (A i x * fderiv ℝ χ x (e i)) * H i x * φ x) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          dsimp only
          rw [sub_mul, add_mul, Finset.sum_mul]
      _ = _ := by
        have hs := integral_sub (hSφ.add hJ) hsum
        simp only [Pi.add_apply] at hs
        rw [hs, integral_add hSφ hJ,
          integral_finsetSum Finset.univ (fun i _ => hC i)]
  rw [htarget]
  have hcommL : (fun x => ρ x * (χ x * W x) * fderiv ℝ φ x v) =
      fun x => (ρ x * χ x) * W x * fderiv ℝ φ x v := by funext x; ring
  have hcommF (i) : (fun x => A i x * (χ x * H i x) * fderiv ℝ φ x (e i)) =
      fun x => (A i x * χ x) * H i x * fderiv ℝ φ x (e i) := by funext x; ring
  simp_rw [hcommL, hcommF]
  linarith only [hh]


private lemma cutoff_gradient_flux
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {μ : Measure Z} {Ω : Set Z} (hΩ : IsOpen Ω)
    {W H J A χ : Z → ℝ} (d e : Z)
    (hW : LocallyIntegrable W μ) (hH : LocallyIntegrable H μ)
    (hJ : LocallyIntegrable J μ) (hA : ContDiffOn ℝ ∞ A Ω) (hχ : ContDiff ℝ ∞ χ)
    (hweak : ∀ φ : Z → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x, W x * fderiv ℝ φ x e ∂μ) = -∫ x, J x * φ x ∂μ)
    {φ : Z → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) :
    (∫ x, A x * (χ x * H x + fderiv ℝ χ x d * W x) * fderiv ℝ φ x e ∂μ) =
      (∫ x, A x * (χ x * H x) * fderiv ℝ φ x e ∂μ) -
        ∫ x, (A x * fderiv ℝ χ x d * J x +
          fderiv ℝ (fun y => A y * fderiv ℝ χ y d) x e * W x) * φ x ∂μ := by
  have hdχ : ContDiff ℝ ∞ (fun x => fderiv ℝ χ x d) :=
    (hχ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hAc := hA.mul hdχ.contDiffOn
  have hi₁ : Integrable (fun x => (A x * χ x) * H x * fderiv ℝ φ x e) μ :=
    integrable_local_coefficient_test hΩ hH (hA.continuousOn.mul hχ.continuous.continuousOn)
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply ℝ e) ((tsupport_fderiv_apply_subset ℝ e).trans hφs)
  have hi₂ : Integrable (fun x => (A x * fderiv ℝ χ x d) * W x * fderiv ℝ φ x e) μ :=
    integrable_local_coefficient_test hΩ hW hAc.continuousOn
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply ℝ e) ((tsupport_fderiv_apply_subset ℝ e).trans hφs)
  have hh := integral_weak_product_deriv hΩ e hW hJ hAc hweak hφ hφc hφs
  calc
    _ = (∫ x, (A x * χ x) * H x * fderiv ℝ φ x e ∂μ) +
        ∫ x, (A x * fderiv ℝ χ x d) * W x * fderiv ℝ φ x e ∂μ := by
      rw [← integral_add hi₁ hi₂]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp only; ring
    _ = _ := by
      rw [hh, sub_eq_add_neg]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp only; ring

private lemma localized_divergence_equation
    {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [Fintype ι]
    {μ : Measure Z} {Ω : Set Z} (hΩ : IsOpen Ω)
    {W S ρ χ : Z → ℝ} {A H J : ι → Z → ℝ} (v : Z) (d e : ι → Z)
    (hW : LocallyIntegrable W μ) (hS : LocallyIntegrable S μ)
    (hH : ∀ i, LocallyIntegrable (H i) μ) (hJ : ∀ i, LocallyIntegrable (J i) μ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hA : ∀ i, ContDiffOn ℝ ∞ (A i) Ω)
    (hχ : ContDiff ℝ ∞ χ)
    (hspace : ∀ i (φ : Z → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∫ x, W x * fderiv ℝ φ x (e i) ∂μ) = -∫ x, J i x * φ x ∂μ)
    (hweak : ∀ φ : Z → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω →
      (∫ x, ρ x * W x * fderiv ℝ φ x v ∂μ) =
        (∑ i, ∫ x, A i x * H i x * fderiv ℝ φ x (e i) ∂μ) - ∫ x, S x * φ x ∂μ)
    {φ : Z → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) :
    (∫ x, ρ x * (χ x * W x) * fderiv ℝ φ x v ∂μ) =
      (∑ i, ∫ x, A i x * (χ x * H i x + fderiv ℝ χ x (d i) * W x) *
        fderiv ℝ φ x (e i) ∂μ) -
      ∫ x, (χ x * S x + ρ x * fderiv ℝ χ x v * W x -
        ∑ i, (A i x * fderiv ℝ χ x (e i) * H i x +
          A i x * fderiv ℝ χ x (d i) * J i x +
          fderiv ℝ (fun y => A i y * fderiv ℝ χ y (d i)) x (e i) * W x)) * φ x ∂μ := by
  classical
  let L := fun x => χ x * S x + ρ x * fderiv ℝ χ x v * W x -
    ∑ i, A i x * fderiv ℝ χ x (e i) * H i x
  let C := fun i x => A i x * fderiv ℝ χ x (d i) * J i x +
    fderiv ℝ (fun y => A i y * fderiv ℝ χ y (d i)) x (e i) * W x
  have hdχ (z : Z) : ContDiff ℝ ∞ (fun x => fderiv ℝ χ x z) :=
    (hχ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hlocal {f c : Z → ℝ} (hf : LocallyIntegrable f μ)
      (hc : ContinuousOn c Ω) : Integrable (fun x => c x * f x * φ x) μ :=
    integrable_local_coefficient_test hΩ hf hc hφ.continuous hφc hφs
  have hC (i) : Integrable (fun x => C i x * φ x) μ := by
    have hi₁ := hlocal (hJ i) ((hA i).mul (hdχ (d i)).contDiffOn).continuousOn
    have hcoef : ContDiffOn ℝ ∞ (fun x => A i x * fderiv ℝ χ x (d i)) Ω :=
      (hA i).mul (hdχ (d i)).contDiffOn
    have hdcoef : ContDiffOn ℝ ∞
        (fun x => fderiv ℝ (fun y => A i y * fderiv ℝ χ y (d i)) x (e i)) Ω :=
      (hcoef.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
    have hi₂ := hlocal hW hdcoef.continuousOn
    convert hi₁.add hi₂ using 1
    funext x
    simp only [C, Pi.add_apply, add_mul]
  have hL : Integrable (fun x => L x * φ x) μ := by
    have hi₁ := hlocal hS hχ.continuous.continuousOn
    have hi₂ := hlocal hW (hρ.mul (hdχ v).contDiffOn).continuousOn
    have hi₃ (i) := hlocal (hH i) ((hA i).mul (hdχ (e i)).contDiffOn).continuousOn
    have hi := (hi₁.add hi₂).sub (integrable_finsetSum Finset.univ (fun i _ => hi₃ i))
    convert hi using 1
    funext x
    simp only [L, Pi.sub_apply, Pi.add_apply, sub_mul, add_mul, Finset.sum_mul]
  have hh := cutoff_weighted_weak_equation hΩ v e hW hS hH hρ hA hχ hweak hφ hφc hφs
  have hflux (i) := cutoff_gradient_flux hΩ (d i) (e i) hW (hH i) (hJ i)
    (hA i) hχ (hspace i) hφ hφc hφs
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hflux i)
  rw [Finset.sum_sub_distrib] at hsum
  have hsource :
      (∫ x, (χ x * S x + ρ x * fderiv ℝ χ x v * W x -
        ∑ i, (A i x * fderiv ℝ χ x (e i) * H i x +
          A i x * fderiv ℝ χ x (d i) * J i x +
          fderiv ℝ (fun y => A i y * fderiv ℝ χ y (d i)) x (e i) * W x)) * φ x ∂μ) =
        (∫ x, L x * φ x ∂μ) - ∑ i, ∫ x, C i x * φ x ∂μ := by
    have hi : Integrable (fun x => ∑ i, C i x * φ x) μ := by
      simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ (fun i _ => hC i)
    calc
      _ = ∫ x, L x * φ x - ∑ i, C i x * φ x ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          dsimp only [L, C]
          simp only [add_mul, sub_mul, Finset.sum_mul, Finset.sum_add_distrib]
          ring
      _ = _ := by
        rw [integral_sub hL hi, integral_finsetSum Finset.univ (fun i _ => hC i)]
  rw [hsource, hsum]
  change _ = _ - ∫ x, L x * φ x ∂μ at hh
  linarith only [hh]


private def scalarLpMultiplier {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {χ : Y → ℝ} (hχ : MemLp χ ∞ ν) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f => hχ.toLp χ • f
      map_add' := fun f g => Lp.add_smul (hχ.toLp χ) f g
      map_smul' := fun r f => (Lp.smul_comm r (hχ.toLp χ) f).symm }
    ‖hχ.toLp χ‖ (fun f => Lp.norm_smul_le (hχ.toLp χ) f)

private lemma scalarLpMultiplier_coeFn {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {χ : Y → ℝ} (hχ : MemLp χ ∞ ν) (f : Lp ℝ 2 ν) :
    (scalarLpMultiplier hχ f : Y → ℝ) =ᵐ[ν] fun x => χ x * f x := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hχ.toLp χ) f, hχ.coeFn_toLp] with x hm hx
  exact hm.trans (congrArg (fun z : ℝ => z * f x) hx)

private lemma localized_source_lp_bound
    {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] {μ : Measure Z}
    {c₀ c₁ : Z → ℝ} {a b c : ι → Z → ℝ}
    (hc₀ : MemLp c₀ ∞ μ) (hc₁ : MemLp c₁ ∞ μ)
    (ha : ∀ i, MemLp (a i) ∞ μ) (hb : ∀ i, MemLp (b i) ∞ μ)
    (hc : ∀ i, MemLp (c i) ∞ μ)
    (S W : Lp ℝ 2 μ) (H J : ι → Lp ℝ 2 μ) :
    ∃ T : Lp ℝ 2 μ,
      (T =ᵐ[μ] fun x => c₀ x * S x + c₁ x * W x -
        ∑ i, (a i x * H i x + b i x * J i x + c i x * W x)) ∧
      ‖T‖ ≤ ‖scalarLpMultiplier hc₀‖ * ‖S‖ + ‖scalarLpMultiplier hc₁‖ * ‖W‖ +
        ∑ i, (‖scalarLpMultiplier (ha i)‖ * ‖H i‖ +
          ‖scalarLpMultiplier (hb i)‖ * ‖J i‖ + ‖scalarLpMultiplier (hc i)‖ * ‖W‖) := by
  classical
  let X := fun i => scalarLpMultiplier (ha i) (H i) +
    scalarLpMultiplier (hb i) (J i) + scalarLpMultiplier (hc i) W
  have hX (i) : X i =ᵐ[μ] fun x => a i x * H i x + b i x * J i x + c i x * W x := by
    filter_upwards [Lp.coeFn_add (scalarLpMultiplier (ha i) (H i) +
        scalarLpMultiplier (hb i) (J i)) (scalarLpMultiplier (hc i) W),
      Lp.coeFn_add (scalarLpMultiplier (ha i) (H i)) (scalarLpMultiplier (hb i) (J i)),
      scalarLpMultiplier_coeFn (ha i) (H i), scalarLpMultiplier_coeFn (hb i) (J i),
      scalarLpMultiplier_coeFn (hc i) W] with x h₁ h₂ h₃ h₄ h₅
    change (scalarLpMultiplier (ha i) (H i) + scalarLpMultiplier (hb i) (J i) +
      scalarLpMultiplier (hc i) W) x = _
    rw [h₁, Pi.add_apply, h₂, Pi.add_apply, h₃, h₄, h₅]
  let T := scalarLpMultiplier hc₀ S + scalarLpMultiplier hc₁ W - ∑ i, X i
  refine ⟨T, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub (scalarLpMultiplier hc₀ S + scalarLpMultiplier hc₁ W) (∑ i, X i),
      Lp.coeFn_add (scalarLpMultiplier hc₀ S) (scalarLpMultiplier hc₁ W),
      scalarLpMultiplier_coeFn hc₀ S, scalarLpMultiplier_coeFn hc₁ W,
      Lp.coeFn_fun_finsetSum Finset.univ X, ae_all_iff.mpr hX] with x h₁ h₂ h₃ h₄ h₅ h₆
    change (scalarLpMultiplier hc₀ S + scalarLpMultiplier hc₁ W - ∑ i, X i) x = _
    rw [h₁, Pi.sub_apply, h₂, Pi.add_apply, h₃, h₄, h₅]
    simp only [h₆]
  · have hXn (i) : ‖X i‖ ≤ ‖scalarLpMultiplier (ha i)‖ * ‖H i‖ +
        ‖scalarLpMultiplier (hb i)‖ * ‖J i‖ + ‖scalarLpMultiplier (hc i)‖ * ‖W‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((scalarLpMultiplier (ha i)).le_opNorm _)
          ((scalarLpMultiplier (hb i)).le_opNorm _))) ((scalarLpMultiplier (hc i)).le_opNorm _))
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((scalarLpMultiplier hc₀).le_opNorm _)
        ((scalarLpMultiplier hc₁).le_opNorm _)))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hXn i)))


omit [FiniteDimensional ℝ E] in
private lemma product_pairing_memLp
    {O : Set Eucl} {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (W : Lp ℝ 2 (ν.prod (volume.restrict O)))
    {ψ : Eucl → ℝ} (hψ : MemLp ψ 2 (volume.restrict O)) :
    MemLp (fun t => ∫ y in O, W (t, y) * ψ y) 2 ν ∧
      ∀ τ : Lp ℝ 2 ν,
        (∫ t, τ t * (∫ y in O, W (t, y) * ψ y) ∂ν) =
          ∫ p, τ p.1 * W p * ψ p.2 ∂ν.prod (volume.restrict O) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (volume.restrict O)) := Lp.SecondCountableTopology
  let P := Lp.curry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) W
  let Ψ := hψ.toLp ψ
  let p := (innerSL ℝ Ψ).compLpL 2 ν P
  have hP : ∀ᵐ t ∂ν, (P t : Eucl → ℝ) =ᵐ[volume.restrict O] fun y => W (t, y) :=
    Lp.curry_coeFn (𝕜 := ℝ) (by norm_num) W
  have hp : p =ᵐ[ν] fun t => ∫ y in O, W (t, y) * ψ y := by
    filter_upwards [(innerSL ℝ Ψ).coeFn_compLpL P, hP] with t ht hpt
    rw [ht]
    change inner ℝ Ψ (P t) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp, hpt] with y hy hpy
    simp only [Ψ, hy, hpy, Real.inner_apply]
    exact mul_comm _ _
  refine ⟨(memLp_congr_ae hp).mp (Lp.memLp p), ?_⟩
  intro τ
  have hh := integral_mul_integral_lp_eq_integral_prod P W (hP.mono fun _ h => h.symm) τ hψ
  calc
    _ = ∫ t, τ t * (∫ y in O, P t y * ψ y) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hP] with t ht
      congr 1
      apply integral_congr_ae
      filter_upwards [ht] with y hy
      rw [hy]
    _ = _ := hh

omit [FiniteDimensional ℝ E] in
private lemma product_pairing_raw_time_test
    {O : Set Eucl} {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (W : Lp ℝ 2 (ν.prod (volume.restrict O)))
    {ψ : Eucl → ℝ} (hψ : MemLp ψ 2 (volume.restrict O))
    {τ : Y → ℝ} (hτ : MemLp τ 2 ν) :
    Integrable (fun p => τ p.1 * W p * ψ p.2) (ν.prod (volume.restrict O)) ∧
      (∫ t, τ t * (∫ y in O, W (t, y) * ψ y) ∂ν) =
        ∫ p, τ p.1 * W p * ψ p.2 ∂ν.prod (volume.restrict O) := by
  have hi := (Lp.memLp W).integrable_mul_tensor (hτ.toLp τ) (hψ.toLp ψ)
  have hprodτ := (Measure.quasiMeasurePreserving_fst
    (μ := ν) (ν := volume.restrict O)).ae hτ.coeFn_toLp
  have hprodψ := (Measure.quasiMeasurePreserving_snd
    (μ := ν) (ν := volume.restrict O)).ae hψ.coeFn_toLp
  refine ⟨hi.congr ?_, ?_⟩
  · filter_upwards [hprodτ, hprodψ] with p ht hψp
    rw [ht, hψp]
  · have hh := (product_pairing_memLp W hψ).2 (hτ.toLp τ)
    calc
      _ = ∫ t, hτ.toLp τ t * (∫ y in O, W (t, y) * ψ y) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hτ.coeFn_toLp] with t ht
        rw [ht]
      _ = _ := hh.trans (integral_congr_ae (hprodτ.mono fun p hp => by dsimp only; rw [hp]))


private lemma tsupport_tensor_mul_subset {Z : Type*} [TopologicalSpace Z]
    {η : ℝ → ℝ} {ψ : Z → ℝ} :
    tsupport (fun p : ℝ × Z => η p.1 * ψ p.2) ⊆ tsupport η ×ˢ tsupport ψ := by
  apply closure_minimal
  · intro p hp
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
    exact ⟨subset_tsupport η hp.1, subset_tsupport ψ hp.2⟩
  · exact (isClosed_tsupport η).prod (isClosed_tsupport ψ)

private lemma fderiv_tensor_mul {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {η : ℝ → ℝ} {ψ : Z → ℝ} (hη : Differentiable ℝ η) (hψ : Differentiable ℝ ψ)
    (p : ℝ × Z) (a : ℝ) (z : Z) :
    fderiv ℝ (fun p : ℝ × Z => η p.1 * ψ p.2) p (a, z) =
      ψ p.2 * (deriv η p.1 * a) + η p.1 * fderiv ℝ ψ p.2 z := by
  have hηp : DifferentiableAt ℝ (fun p : ℝ × Z => η p.1) p :=
    hη.differentiableAt.comp p differentiableAt_fst
  have hψp : DifferentiableAt ℝ (fun p : ℝ × Z => ψ p.2) p :=
    hψ.differentiableAt.comp p differentiableAt_snd
  rw [fderiv_fun_mul hηp hψp]
  change η p.1 * (fderiv ℝ (ψ ∘ Prod.snd) p) (a, z) +
    ψ p.2 * (fderiv ℝ (η ∘ Prod.fst) p) (a, z) = _
  rw [fderiv_comp p hψ.differentiableAt differentiableAt_snd,
    fderiv_comp p hη.differentiableAt differentiableAt_fst, fderiv_snd, fderiv_fst]
  change η p.1 * fderiv ℝ ψ p.2 z + ψ p.2 * fderiv ℝ η p.1 a = _
  rw [fderiv_eq_deriv_mul]
  ring

omit [FiniteDimensional ℝ E] in
private lemma product_flux_zero_boundary
    {a b r : ℝ} (hab : a < b) (har : a < r) (hrb : r ≤ b)
    {O : Set Eucl}
    (W S : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (Q : Fin (Module.finrank ℝ E) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    {ψ : Eucl → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ O)
    (hpzero : (fun t => ∫ y in O, W (t, y) * ψ y) =ᵐ[volume.restrict (Icc a r)] 0)
    (hweak : ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ O →
      (∫ p, W p * fderiv ℝ φ p (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) =
      (∑ j, ∫ p, Q j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) -
      ∫ p, S p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) :
    let P := fun t => ∫ y in O, W (t, y) * ψ y
    let R := fun t => (∫ y in O, S (t, y) * ψ y) -
      ∑ j, ∫ y in O, Q j (t, y) * fderiv ℝ ψ y (EuclideanSpace.single j 1)
    ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η b = 0 →
      Integrable (fun t => deriv η t * P t + η t * R t) (volume.restrict (Icc a b)) ∧
      (∫ t in Icc a b, deriv η t * P t + η t * R t) = 0 := by
  classical
  intro P R
  let μ := volume.restrict (Icc a b)
  have hψm : MemLp ψ 2 (volume.restrict O) :=
    hψ.continuous.memLp_of_hasCompactSupport hψc
  have hdψm (j) : MemLp (fun y => fderiv ℝ ψ y (EuclideanSpace.single j 1)) 2
      (volume.restrict O) :=
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hψc.fderiv_apply ℝ (EuclideanSpace.single j 1))
  have hP : MemLp P 2 μ := (product_pairing_memLp W hψm).1
  have hS : MemLp (fun t => ∫ y in O, S (t, y) * ψ y) 2 μ :=
    (product_pairing_memLp S hψm).1
  have hQ (j) : MemLp (fun t => ∫ y in O,
      Q j (t, y) * fderiv ℝ ψ y (EuclideanSpace.single j 1)) 2 μ :=
    (product_pairing_memLp (Q j) (hdψm j)).1
  have hR : MemLp R 2 μ := hS.sub (memLp_finsetSum Finset.univ (fun j _ => hQ j))
  apply zero_initial_boundary_of_local_weak_deriv hab har hrb
    (hP.integrable (by norm_num)) (hR.integrable (by norm_num)) hpzero
  intro η hη hηc hηs
  have hηm : MemLp η 2 μ := hη.continuous.memLp_of_hasCompactSupport hηc
  have hdηm : MemLp (deriv η) 2 μ :=
    (hη.continuous_deriv (by simp)).memLp_of_hasCompactSupport hηc.deriv
  have htensor : HasCompactSupport (fun p : ℝ × Eucl => η p.1 * ψ p.2) :=
    (hηc.isCompact.prod hψc.isCompact).of_isClosed_subset (isClosed_tsupport _)
      tsupport_tensor_mul_subset
  have hh := hweak (fun p => η p.1 * ψ p.2)
    ((hη.comp contDiff_fst).mul (hψ.comp contDiff_snd)) htensor
    (tsupport_tensor_mul_subset.trans (prod_mono hηs hψs))
  have hpoint := fderiv_tensor_mul (hη.differentiable (by simp)) (hψ.differentiable (by simp))
  have hleft : (∫ p, W p * fderiv ℝ (fun q : ℝ × Eucl => η q.1 * ψ q.2) p (1, 0)
      ∂μ.prod (volume.restrict O)) = ∫ t, deriv η t * P t ∂μ := by
    rw [(product_pairing_raw_time_test W hψm hdηm).2]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by dsimp only; rw [hpoint]; simp; ring
  have hflux (j) : (∫ p, Q j p *
      fderiv ℝ (fun q : ℝ × Eucl => η q.1 * ψ q.2) p (0, EuclideanSpace.single j 1)
      ∂μ.prod (volume.restrict O)) =
        ∫ t, η t * (∫ y in O, Q j (t, y) * fderiv ℝ ψ y (EuclideanSpace.single j 1)) ∂μ := by
    rw [(product_pairing_raw_time_test (Q j) (hdψm j) hηm).2]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by dsimp only; rw [hpoint]; simp; ring
  have hsource : (∫ p, S p * (η p.1 * ψ p.2) ∂μ.prod (volume.restrict O)) =
      ∫ t, η t * (∫ y in O, S (t, y) * ψ y) ∂μ := by
    rw [(product_pairing_raw_time_test S hψm hηm).2]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by dsimp only; ring
  rw [hleft, hsource] at hh
  have hsumFlux := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hflux j)
  rw [hsumFlux] at hh
  have hiS : Integrable (fun t => η t * (∫ y in O, S (t, y) * ψ y)) μ :=
    (hηm.mul (r := 1) hS).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1)
  have hiQ (j) : Integrable (fun t => η t * (∫ y in O, Q j (t, y) *
      fderiv ℝ ψ y (EuclideanSpace.single j 1))) μ :=
    (hηm.mul (r := 1) (hQ j)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1)
  have hRint : (∫ t, η t * R t ∂μ) =
      (∫ t, η t * (∫ y in O, S (t, y) * ψ y) ∂μ) -
        ∑ j, ∫ t, η t * (∫ y in O, Q j (t, y) *
          fderiv ℝ ψ y (EuclideanSpace.single j 1)) ∂μ := by
    have hsum : Integrable (fun t => ∑ j, η t * (∫ y in O, Q j (t, y) *
        fderiv ℝ ψ y (EuclideanSpace.single j 1))) μ := by
      simpa only [Finset.sum_apply] using integrable_finsetSum Finset.univ (fun j _ => hiQ j)
    simp only [R, mul_sub, Finset.mul_sum]
    rw [integral_sub hiS hsum, integral_finsetSum Finset.univ (fun j _ => hiQ j)]
  rw [setIntegral_congr_set Ioo_ae_eq_Icc, setIntegral_congr_set Ioo_ae_eq_Icc]
  change (∫ t, deriv η t * P t ∂μ) = -∫ t, η t * R t ∂μ
  rw [hRint]
  linarith only [hh]


omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma chartPushedRaw_smoothOn (α : M) {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    ContDiffOn ℝ ∞ (Chart.chartPushedRaw I α ψ) (Chart.chartTargetEuclid (I := I) α) := by
  have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (ψ ∘ (extChartAt I α).symm) (extChartAt I α).target :=
    hψ.contMDiffOn.comp (contMDiffOn_extChartAt_symm (I := I) α)
      (fun y hy => (extChartAt I α).map_target hy)
  have he : ContDiffOn ℝ ∞
      ((ψ ∘ (extChartAt I α).symm) ∘ (toEuclidean (E := E)).symm)
      (Chart.chartTargetEuclid (I := I) α) := by
    apply hcomp.contDiffOn.comp (toEuclidean (E := E)).symm.contDiff.contDiffOn
    intro y hy
    rwa [Chart.chartTargetEuclid_eq_preimage_symm] at hy
  exact he.congr (fun y hy => Chart.chartPushedRaw_apply_of_mem α ψ hy)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma exists_compact_chart_test
    (α : M) {O K : Set Eucl} (hO : IsOpen O)
    (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hK : IsCompact K) (hKO : K ⊆ O)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    ∃ ζ : Eucl → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ O ∧
      ∀ y ∈ K, ζ y = ψ ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) ∧
        fderiv ℝ ζ y = fderiv ℝ (Chart.chartPushedRaw I α ψ) y := by
  obtain ⟨δ, θ, hδ, _, hθ, hθc, _, hθone, hθs⟩ :=
    exists_smooth_cutoff_with_neighborhood hK hO hKO
  let ζ := fun y => θ y * Chart.chartPushedRaw I α ψ y
  have hζs : tsupport ζ ⊆ O := tsupport_mul_subset_left.trans hθs
  have hζ : ContDiff ℝ ∞ ζ :=
    (hθ.contDiffOn.mul ((chartPushedRaw_smoothOn α hψ).mono hOs)).contDiff_of_tsupport_subset
      hO hζs
  refine ⟨ζ, hζ, hθc.mul_right, hζs, ?_⟩
  intro y hy
  have hnear : ζ =ᶠ[𝓝 y] Chart.chartPushedRaw I α ψ := by
    filter_upwards [Metric.isOpen_thickening.mem_nhds
      (Metric.self_subset_thickening hδ K hy)] with z hz
    change θ z * Chart.chartPushedRaw I α ψ z = _
    rw [hθone z (Metric.thickening_subset_cthickening δ K hz), one_mul]
  refine ⟨?_, hnear.fderiv_eq⟩
  exact hnear.eq_of_nhds.trans (Chart.chartPushedRaw_apply_of_mem α ψ (hOs (hKO hy)))

omit [FiniteDimensional ℝ E] in
private lemma product_pairing_congr_on_support
    {ν : Measure ℝ} {O K : Set Eucl}
    (W : Lp ℝ 2 (ν.prod (volume.restrict O)))
    (hW : ∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → W p = 0)
    {ψ ζ : Eucl → ℝ} (heq : ∀ y ∈ K, ψ y = ζ y) :
    (fun t => ∫ y in O, W (t, y) * ψ y) =ᵐ[ν]
      (fun t => ∫ y in O, W (t, y) * ζ y) := by
  filter_upwards [Measure.ae_ae_of_ae_prod hW] with t ht
  apply integral_congr_ae
  filter_upwards [ht] with y hy
  by_cases h : y ∈ K
  · rw [heq y h]
  · rw [hy h, zero_mul, zero_mul]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma product_flux_native_chart_test
    {a b r : ℝ} (hab : a < b) (har : a < r) (hrb : r ≤ b)
    (α : M) {O K : Set Eucl} (hO : IsOpen O)
    (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hK : IsCompact K) (hKO : K ⊆ O)
    (W S : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (Q : Fin (Module.finrank ℝ E) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hW : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O),
      p.2 ∉ K → W p = 0)
    (hS : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O),
      p.2 ∉ K → S p = 0)
    (hQ : ∀ j, ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O),
      p.2 ∉ K → Q j p = 0)
    (hzero : W =ᵐ[(volume.restrict (Icc a r)).prod (volume.restrict O)] 0)
    (hweak : ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ O →
      (∫ p, W p * fderiv ℝ φ p (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) =
      (∑ j, ∫ p, Q j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) -
      ∫ p, S p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    let P := fun t => ∫ y in O, W (t, y) * Chart.chartPushedRaw I α ψ y
    let R := fun t => (∫ y in O, S (t, y) * Chart.chartPushedRaw I α ψ y) -
      ∑ j, ∫ y in O, Q j (t, y) *
        fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1)
    ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η b = 0 →
      Integrable (fun t => deriv η t * P t + η t * R t) (volume.restrict (Icc a b)) ∧
      (∫ t in Icc a b, deriv η t * P t + η t * R t) = 0 := by
  classical
  intro P R
  obtain ⟨ζ, hζ, hζc, hζs, heq⟩ := exists_compact_chart_test α hO hOs hK hKO hψ
  have hval : ∀ y ∈ K, Chart.chartPushedRaw I α ψ y = ζ y := by
    intro y hy
    rw [Chart.chartPushedRaw_apply_of_mem α ψ (hOs (hKO hy))]
    exact (heq y hy).1.symm
  have hgrad (j) : ∀ y ∈ K,
      fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1) =
        fderiv ℝ ζ y (EuclideanSpace.single j 1) := by
    intro y hy
    rw [(heq y hy).2]
  have heP := product_pairing_congr_on_support W hW hval
  have heS := product_pairing_congr_on_support S hS hval
  have heQ (j) := product_pairing_congr_on_support (Q j) (hQ j) (hgrad j)
  have hpzero : (fun t => ∫ y in O, W (t, y) * ζ y) =ᵐ[volume.restrict (Icc a r)] 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hzero] with t ht
    change (∫ y in O, W (t, y) * ζ y) = 0
    calc
      _ = ∫ y in O, (0 : ℝ) := integral_congr_ae (ht.mono fun y hy => by simp [hy])
      _ = 0 := integral_zero _ _
  intro η hη hηb
  obtain ⟨hi, hv⟩ := product_flux_zero_boundary hab har hrb W S Q hζ hζc hζs
    hpzero hweak η hη hηb
  have he : (fun t => deriv η t * P t + η t * R t) =ᵐ[volume.restrict (Icc a b)]
      (fun t => deriv η t * (∫ y in O, W (t, y) * ζ y) + η t *
        ((∫ y in O, S (t, y) * ζ y) -
          ∑ j, ∫ y in O, Q j (t, y) * fderiv ℝ ζ y (EuclideanSpace.single j 1))) := by
    filter_upwards [heP, heS, ae_all_iff.2 heQ] with t htP htS htQ
    dsimp only [P, R]
    rw [htP, htS]
    simp_rw [htQ]
  exact ⟨hi.congr he.symm, (integral_congr_ae he).trans hv⟩

omit [FiniteDimensional ℝ E] in
private lemma integrable_coefficient_on_precompact
    {O : Set Eucl} (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    {c f : Eucl → ℝ} (hc : ContinuousOn c (closure O))
    (hf : MemLp f 2 (volume.restrict O)) :
    Integrable (fun y => c y * f y) (volume.restrict O) := by
  let : IsFiniteMeasure (volume.restrict O) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hOc.measure_lt_top
  exact ((hc.memLp_top_of_subset_isCompact hOc hO subset_closure).fun_mul (r := 2) hf)
    |>.integrable (by norm_num)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma coordinate_pairing_integrable
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {f : Eucl → ℝ} (hf : MemLp f 2 (volume.restrict O))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    Integrable (fun y => densityOnEuclid g α y * f y * Chart.chartPushedRaw I α ψ y)
      (volume.restrict O) := by
  have hc := ((densityOnEuclid_contDiffOn g α).continuousOn.mono hOs).mul
    ((chartPushedRaw_smoothOn α hψ).continuousOn.mono hOs)
  convert integrable_coefficient_on_precompact hO.measurableSet hOc hc hf using 1
  ext y
  dsimp only [Pi.mul_apply]
  ring

omit [T2Space M] [SigmaCompactSpace M] in
private lemma coordinate_flux_term_integrable
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (i j : Fin (Module.finrank ℝ E)) {f : Eucl → ℝ}
    (hf : MemLp f 2 (volume.restrict O))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    Integrable (fun y => weightedInvGramOnEuclid g α i j y * f y *
      fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1))
      (volume.restrict O) := by
  have hs := chartPushedRaw_smoothOn α hψ
  have hopen : IsOpen (Chart.chartTargetEuclid (I := I) α) := by
    rw [Chart.chartTargetEuclid_eq_preimage_symm]
    exact (isOpen_extChartAt_target (I := I) α).preimage (toEuclidean (E := E)).symm.continuous
  have hd := hs.continuousOn_fderiv_of_isOpen hopen (by simp)
  have hd' : ContinuousOn (fun y => fderiv ℝ (Chart.chartPushedRaw I α ψ) y
      (EuclideanSpace.single j 1)) (closure O) :=
    (hd.clm_apply continuousOn_const).mono hOs
  have hc := ((weightedInvGramOnEuclid_contDiffOn g α i j).continuousOn.mono hOs).mul hd'
  convert integrable_coefficient_on_precompact hO.measurableSet hOc hc hf using 1
  ext y
  dsimp only [Pi.mul_apply]
  ring

private lemma coordinate_lift_source_pairing
    (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) (F : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    {P T : Eucl → ℝ} (hPm : Measurable P) (hPc : HasCompactSupport P)
    (hPs : tsupport P ⊆ O) (hPl : MemLp P 2 (volume.restrict O))
    (hTm : Measurable T) (hTc : HasCompactSupport T) (hTs : tsupport T ⊆ O)
    (hTl : MemLp T 2 (volume.restrict O))
    (ha : (scalarH1ToL2 g a : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      Chart.chartPullback I α P)
    (hF : (F : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] Chart.chartPullback I α T)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) :
    (∫ x, F x * ψ x ∂riemannianVolumeMeasure I M h) -
      (∫ x, metricScalarAt h x * scalarH1ToL2 g a x * ψ x
        ∂riemannianVolumeMeasure I M h) =
      ∫ y in O, densityOnEuclid h α y *
        (T y - Chart.chartPushedRaw I α (metricScalarAt h) y * P y) *
          Chart.chartPushedRaw I α ψ y := by
  have htarget := subset_closure.trans hOs
  have hsource := integral_of_coordinate_representative g h hb α htarget
    hTm hTc hTs hF ψ hψ.continuous.measurable
  have hcurv := integral_of_coordinate_representative g h hb α htarget
    hPm hPc hPs ha (fun x => metricScalarAt h x * ψ x)
      (((metricScalar_smooth h).continuous.mul hψ.continuous).measurable)
  have hSi : Integrable (fun y => densityOnEuclid h α y * T y *
      Chart.chartPushedRaw I α ψ y) (volume.restrict O) :=
    coordinate_pairing_integrable h α hO hOc hOs hTl hψ
  have hCi : Integrable (fun y => densityOnEuclid h α y * P y *
      Chart.chartPushedRaw I α (fun x => metricScalarAt h x * ψ x) y)
      (volume.restrict O) :=
    coordinate_pairing_integrable h α hO hOc hOs hPl ((metricScalar_smooth h).mul hψ)
  have hSe : (∫ x, F x * ψ x ∂riemannianVolumeMeasure I M h) =
      ∫ y in O, densityOnEuclid h α y * T y * Chart.chartPushedRaw I α ψ y := by
    rw [hsource]
    apply setIntegral_congr_fun hO.measurableSet
    intro y hy
    dsimp only
    rw [Chart.chartPushedRaw_apply_of_mem α ψ (htarget hy)]
  have hCe : (∫ x, metricScalarAt h x * scalarH1ToL2 g a x * ψ x
      ∂riemannianVolumeMeasure I M h) =
      ∫ y in O, densityOnEuclid h α y * P y *
        Chart.chartPushedRaw I α (fun x => metricScalarAt h x * ψ x) y := by
    calc
      _ = ∫ x, scalarH1ToL2 g a x * (metricScalarAt h x * ψ x)
          ∂riemannianVolumeMeasure I M h := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by ring
      _ = _ := hcurv.trans (setIntegral_congr_fun hO.measurableSet fun y hy => by
        rw [Chart.chartPushedRaw_apply_of_mem α _ (htarget hy)])
  rw [hSe, hCe, ← integral_sub hSi hCi]
  apply setIntegral_congr_fun hO.measurableSet
  intro y hy
  dsimp only
  rw [Chart.chartPushedRaw_apply_of_mem α _ (htarget hy),
    Chart.chartPushedRaw_apply_of_mem α _ (htarget hy),
    Chart.chartPushedRaw_apply_of_mem α _ (htarget hy)]
  ring

private lemma native_boundary_of_localized_chart_equation
    (g₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b r : ℝ} (hab : a < b) (har : a < r) (hrb : r ≤ b) {C : ℝ}
    (hb : ∀ t ∈ Icc a b, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (α : M) {O K : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hK : IsCompact K) (hKO : K ⊆ O)
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc a b)))
    (F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 (volume.restrict (Icc a b)))
    (P T : ℝ → Eucl → ℝ)
    (D : Fin (Module.finrank ℝ E) → ℝ → Lp ℝ 2 (volume.restrict O))
    (Mass S : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (Q : Fin (Module.finrank ℝ E) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hraw : ∀ᵐ t ∂volume.restrict (Icc a b),
      Measurable (P t) ∧ HasCompactSupport (P t) ∧ tsupport (P t) ⊆ O ∧
      MemLp (P t) 2 (volume.restrict O) ∧ Measurable (T t) ∧
      HasCompactSupport (T t) ∧ tsupport (T t) ⊆ O ∧ MemLp (T t) 2 (volume.restrict O))
    (hV : ∀ᵐ t ∂volume.restrict (Icc a b),
      (scalarH1ToL2 g₀ (V t) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g₀]
        Chart.chartPullback I α (P t))
    (hF : ∀ᵐ t ∂volume.restrict (Icc a b),
      (F t : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g₀] Chart.chartPullback I α (T t))
    (hD : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i,
      DeGiorgi.HasWeakPartialDeriv i (D i t) (P t) O)
    (hMass : ∀ᵐ t ∂volume.restrict (Icc a b),
      (fun y => Mass (t, y)) =ᵐ[volume.restrict O]
        fun y => densityOnEuclid (g t) α y * P t y)
    (hS : ∀ᵐ t ∂volume.restrict (Icc a b),
      (fun y => S (t, y)) =ᵐ[volume.restrict O] fun y => densityOnEuclid (g t) α y *
        (T t y - Chart.chartPushedRaw I α (metricScalarAt (g t)) y * P t y))
    (hQ : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ j,
      (fun y => Q j (t, y)) =ᵐ[volume.restrict O]
        fun y => ∑ i, weightedInvGramOnEuclid (g t) α i j y * D i t y)
    (hMs : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O),
      p.2 ∉ K → Mass p = 0)
    (hSs : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O),
      p.2 ∉ K → S p = 0)
    (hQs : ∀ j, ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O),
      p.2 ∉ K → Q j p = 0)
    (hzero : Mass =ᵐ[(volume.restrict (Icc a r)).prod (volume.restrict O)] 0)
    (hweak : ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ O →
      (∫ p, Mass p * fderiv ℝ φ p (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) =
      (∑ j, ∫ p, Q j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) -
      ∫ p, S p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) :
    let pt := projIcc a b hab.le
    let μ := fun t => riemannianVolumeMeasure I M (g (pt t))
    let e := scalarMetricFamilyEnergy g₀ g hb
    ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
      let z := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
      let Pψ := fun t => ∫ x, scalarH1ToL2 g₀ (V t) x * ψ x ∂μ t
      let Qψ := fun t => (∫ x, F t x * ψ x ∂μ t) - e (pt t) (V t) z -
        ∫ x, metricScalarAt (g (pt t)) x * scalarH1ToL2 g₀ (V t) x * ψ x ∂μ t
      ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η b = 0 →
        Integrable (fun t => deriv η t * Pψ t + η t * Qψ t)
          (volume.restrict (Icc a b)) ∧
        (∫ t in Icc a b, deriv η t * Pψ t + η t * Qψ t) = 0 := by
  classical
  intro pt μ e ψ hψ hψc z Pψ Qψ η hη hηb
  obtain ⟨hi, hv⟩ := product_flux_native_chart_test hab har hrb α hO
    (subset_closure.trans hOs) hK hKO Mass S Q hMs hSs hQs hzero hweak hψ η hη hηb
  have he : (fun t => deriv η t * Pψ t + η t * Qψ t) =ᵐ[volume.restrict (Icc a b)]
      (fun t => deriv η t * (∫ y in O, Mass (t, y) * Chart.chartPushedRaw I α ψ y) +
        η t * ((∫ y in O, S (t, y) * Chart.chartPushedRaw I α ψ y) -
          ∑ j, ∫ y in O, Q j (t, y) *
            fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hraw, hV, hF, hD,
      hMass, hS, hQ] with t ht hrawt hVt hFt hDt hMt hSt hQt
    rcases hrawt with ⟨hPm, hPc, hPs, hPl, hTm, hTc, hTs, hTl⟩
    have hpt : (pt t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hab.le ht)
    have hm : Pψ t = ∫ y in O, Mass (t, y) * Chart.chartPushedRaw I α ψ y := by
      dsimp only [Pψ, μ]
      rw [hpt, integral_of_coordinate_representative g₀ (g t) (hb t ht) α
        (subset_closure.trans hOs) hPm hPc hPs hVt ψ hψ.continuous.measurable]
      apply integral_congr_ae
      filter_upwards [hMt, ae_restrict_mem hO.measurableSet] with y hy hyO
      rw [hy, Chart.chartPushedRaw_apply_of_mem α ψ (hOs (subset_closure hyO))]
    have hs := coordinate_lift_source_pairing g₀ (g t) (hb t ht) α hO hOc hOs
      (V t) (F t) hPm hPc hPs hPl hTm hTc hTs hTl hVt hFt hψ
    have hsource : (∫ x, F t x * ψ x ∂riemannianVolumeMeasure I M (g t)) -
        (∫ x, metricScalarAt (g t) x * scalarH1ToL2 g₀ (V t) x * ψ x
          ∂riemannianVolumeMeasure I M (g t)) =
        ∫ y in O, S (t, y) * Chart.chartPushedRaw I α ψ y :=
      hs.trans (integral_congr_ae (hSt.symm.mono fun y hy =>
        congrArg (fun z : ℝ => z * Chart.chartPushedRaw I α ψ y) hy))
    have henergy : e (pt t) (V t) z = ∫ y in O, ∑ i, ∑ j,
        weightedInvGramOnEuclid (g t) α i j y * D i t y *
          fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1) := by
      have hh := (transported_energy_of_coordinate_lift g₀ (g (pt t))
        (hb (pt t) (pt t).property) α hO hOc hOs (V t) hPs hVt
        (fun i => D i t) hDt ψ hψ hψc).2
      calc
        _ = ∫ y in O, ∑ i, ∑ j, weightedInvGramOnEuclid (g (pt t)) α i j y * D i t y *
              fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1) := by
          exact hh
        _ = _ := by rw [hpt]
    have hint i j := coordinate_flux_term_integrable (g t) α hO hOc hOs i j
      (Lp.memLp (D i t)) hψ
    have heflux : e (pt t) (V t) z = ∑ j, ∫ y in O, Q j (t, y) *
        fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1) := by
      rw [henergy]
      calc
        _ = ∑ i, ∑ j, ∫ y in O, weightedInvGramOnEuclid (g t) α i j y * D i t y *
              fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1) := by
          rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
          exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hint i j)
        _ = ∑ j, ∑ i, ∫ y in O, weightedInvGramOnEuclid (g t) α i j y * D i t y *
              fderiv ℝ (Chart.chartPushedRaw I α ψ) y (EuclideanSpace.single j 1) :=
          Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← integral_finsetSum _ (fun i _ => hint i j)]
          apply integral_congr_ae
          filter_upwards [hQt j] with y hy
          rw [hy, Finset.sum_mul]
    rw [hm]
    congr 1
    dsimp only [Qψ, μ]
    rw [hpt, heflux]
    rw [← hsource]
    ring
  exact ⟨hi.congr he.symm, (integral_congr_ae he).trans hv⟩

omit [I.Boundaryless] in
private lemma exists_native_cutoff_forcing_lift
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {χ : Eucl → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
      (S : Lp ℝ 2 (ν.prod (volume.restrict O))),
      ∃ F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g)) 2 ν,
      ∃ T : Y → Eucl → ℝ,
        (∀ t, Measurable (T t) ∧ HasCompactSupport (T t) ∧ tsupport (T t) ⊆ O ∧
          MemLp (T t) 2 (volume.restrict O)) ∧
        (∀ᵐ t ∂ν, (F t : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
          Chart.chartPullback I α (T t)) ∧
        (∀ᵐ t ∂ν, (T t) =ᵐ[volume.restrict O] fun y => χ y * S (t, y)) ∧
        ‖F‖ ≤ C * ‖S‖ := by
  obtain ⟨J, hJ⟩ := exists_local_scalar_pullback g α hO hOc hOs hχ hχc hχs
  refine ⟨‖J‖, norm_nonneg _, ?_⟩
  intro Y _ ν _ S
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (volume.restrict O)) := Lp.SecondCountableTopology
  let v := Lp.curry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) S
  let T := fun t y => χ y * v t y
  let F := J.compLpL 2 ν v
  refine ⟨F, T, ?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨hχ.measurable.mul (Lp.stronglyMeasurable (v t)).measurable,
      hχc.mul_right, tsupport_mul_subset_left.trans hχs, ?_⟩
    exact (hχ.memLp_top_of_hasCompactSupport hχc (volume.restrict O)).fun_mul (r := 2)
      (Lp.memLp (v t))
  · filter_upwards [ContinuousLinearMap.coeFn_compLpL J v] with t ht
    rw [ht]
    exact hJ (v t)
  · filter_upwards [Lp.curry_coeFn (𝕜 := ℝ) (by norm_num) S] with t ht
    exact ht.mono fun y hy => congrArg (χ y * ·) hy
  · have hn := (J.compLpL 2 ν).le_of_opNorm_le (ContinuousLinearMap.norm_compLpL_le J) v
    exact hn.trans_eq (by rw [show ‖v‖ = ‖S‖ from LinearIsometryEquiv.norm_map _ _])

omit [FiniteDimensional ℝ E] in
private lemma compact_product_coefficient_bound
    {a b : ℝ} {O : Set Eucl} (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    {f : ℝ × Eucl → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ closure O)) :
    MemLp f ∞ ((volume.restrict (Icc a b)).prod (volume.restrict O)) := by
  have hh := hf.memLp_top_of_subset_isCompact (isCompact_Icc.prod hOc)
    (measurableSet_Icc.prod hO) (prod_mono Subset.rfl subset_closure)
    (μ := (volume : Measure ℝ).prod volume)
  rwa [← Measure.prod_restrict] at hh

omit [FiniteDimensional ℝ E] in
private lemma coefficient_direction_smooth
    {Ω : Set (ℝ × Eucl)} (hΩ : IsOpen Ω) {f : ℝ × Eucl → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (v : ℝ × Eucl) :
    ContDiffOn ℝ ∞ (fun p => fderiv ℝ f p v) Ω :=
  (hf.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

omit [FiniteDimensional ℝ E] in
private lemma compact_coefficient_jets
    {a b : ℝ} {O : Set Eucl} (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    {Ω : Set (ℝ × Eucl)} (hΩ : IsOpen Ω) (hsub : Icc a b ×ˢ closure O ⊆ Ω)
    {f : ℝ × Eucl → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) :
    MemLp f ∞ ((volume.restrict (Icc a b)).prod (volume.restrict O)) ∧
      (∀ v : ℝ × Eucl, MemLp (fun p => fderiv ℝ f p v) ∞
        ((volume.restrict (Icc a b)).prod (volume.restrict O))) ∧
      (∀ v w : ℝ × Eucl, MemLp (fun p => fderiv ℝ (fun q => fderiv ℝ f q v) p w) ∞
        ((volume.restrict (Icc a b)).prod (volume.restrict O))) := by
  refine ⟨compact_product_coefficient_bound hO hOc (hf.continuousOn.mono hsub), ?_, ?_⟩
  · intro v
    exact compact_product_coefficient_bound hO hOc
      ((coefficient_direction_smooth hΩ hf v).continuousOn.mono hsub)
  · intro v w
    have hc := coefficient_direction_smooth hΩ (coefficient_direction_smooth hΩ hf v) w
    exact compact_product_coefficient_bound hO hOc (hc.continuousOn.mono hsub)

omit [FiniteDimensional ℝ E] in
private lemma fderiv_spatial_eq_joint
    {Ω : Set (ℝ × Eucl)} (hΩ : IsOpen Ω) {f : ℝ × Eucl → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {p : ℝ × Eucl} (hp : p ∈ Ω) (v : Eucl) :
    fderiv ℝ (fun y => f (p.1, y)) p.2 v = fderiv ℝ f p (0, v) := by
  have hd := ((hf.differentiableOn (by simp) p hp).differentiableAt (hΩ.mem_nhds hp))
  have he := hd.hasFDerivAt.comp p.2
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
  exact congrArg (fun L : Eucl →L[ℝ] ℝ => L v) he.fderiv

omit [FiniteDimensional ℝ E] in
private lemma coefficient_spatial_jet_bounds
    {a b : ℝ} {O : Set Eucl} (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    {Ω : Set (ℝ × Eucl)} (hΩ : IsOpen Ω) (hsub : Icc a b ×ˢ closure O ⊆ Ω)
    {f : ℝ × Eucl → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) :
    (∀ v : Eucl, MemLp (fun p => fderiv ℝ (fun y => f (p.1, y)) p.2 v) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O))) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b),
      ContDiffOn ℝ ∞ (fun y => f (t, y)) O) := by
  have hmem : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O), p ∈ Ω := by
    apply (Measure.ae_prod_iff_ae_ae hΩ.measurableSet).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [ae_restrict_mem hO] with y hy
    exact hsub ⟨ht, subset_closure hy⟩
  refine ⟨?_, ?_⟩
  · intro v
    apply (memLp_congr_ae (hmem.mono fun p hp =>
      fderiv_spatial_eq_joint hΩ hf hp v)).mpr
    exact (compact_coefficient_jets hO hOc hΩ hsub hf).2.1 (0, v)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hf.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun y hy => hsub ⟨ht, subset_closure hy⟩)

private lemma exists_native_supported_time_lift
    (g : SmoothRiemannianMetric I M) (α : M) {O K : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
      (W : Lp ℝ 2 (ν.prod (volume.restrict O)))
      (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 (ν.prod (volume.restrict O))),
      (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
        (fun y => D i (t, y)) (fun y => W (t, y)) O) →
      (∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → W p = 0) →
      ∃ V : Lp (TensorH1Compl g 0 0) 2 ν, ∃ P : Y → Eucl → ℝ,
        (∀ t, Measurable (P t) ∧ HasCompactSupport (P t) ∧ tsupport (P t) ⊆ O ∧
          MemLp (P t) 2 (volume.restrict O)) ∧
        (∀ᵐ t ∂ν, (scalarH1ToL2 g (V t) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
          Chart.chartPullback I α (P t)) ∧
        (∀ᵐ t ∂ν, (P t) =ᵐ[volume.restrict O] fun y => W (t, y)) ∧
        ‖V‖ ≤ C * (‖W‖ + ∑ i, ‖D i‖) := by
  obtain ⟨δ, χ, _hδ, _, hχ, hχc, _, hχone, hχs⟩ :=
    exists_smooth_cutoff_with_neighborhood hK hO hKO
  have hχK : ∀ y ∈ K, χ y = 1 := fun y hy =>
    hχone y (Metric.self_subset_cthickening K hy)
  obtain ⟨C, hC, hlift⟩ := exists_native_cutoff_time_lift g α hO hOc hOs hχ hχc hχs
  refine ⟨C, hC, ?_⟩
  intro Y _ ν _ W D hD hW
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (volume.restrict O)) := Lp.SecondCountableTopology
  let w := Lp.curry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) W
  have hw := Lp.curry_coeFn (𝕜 := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) W
  have hd (i) : ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
      (fun y => D i (t, y)) (w t) O := by
    filter_upwards [hD i, hw] with t ht hwt
    exact ht.congr_ae hwt.symm EventuallyEq.rfl
  obtain ⟨V, hV, hVn⟩ := hlift ν w D hd
  let P := fun t y => χ y * w t y
  refine ⟨V, P, ?_, hV, ?_, ?_⟩
  · intro t
    refine ⟨hχ.continuous.measurable.mul (Lp.stronglyMeasurable (w t)).measurable,
      hχc.mul_right, tsupport_mul_subset_left.trans hχs, ?_⟩
    have hc := hχ.continuous.memLp_top_of_hasCompactSupport hχc (volume.restrict O)
    exact hc.fun_mul (r := 2) (Lp.memLp (w t))
  · filter_upwards [hw, Measure.ae_ae_of_ae_prod hW] with t hwt hWt
    filter_upwards [hwt, hWt] with y hy hWy
    change χ y * w t y = W (t, y)
    rw [hy]
    by_cases hyK : y ∈ K
    · rw [hχK y hyK, one_mul]
    · rw [hWy hyK, mul_zero]
  · exact hVn.trans_eq (by rw [show ‖w‖ = ‖W‖ from LinearIsometryEquiv.norm_map _ _])

omit [I.Boundaryless] in
private lemma exists_native_supported_forcing_lift
    (g : SmoothRiemannianMetric I M) (α : M) {O K : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
      (S : Lp ℝ 2 (ν.prod (volume.restrict O))),
      (∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → S p = 0) →
      ∃ F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g)) 2 ν,
      ∃ T : Y → Eucl → ℝ,
        (∀ t, Measurable (T t) ∧ HasCompactSupport (T t) ∧ tsupport (T t) ⊆ O ∧
          MemLp (T t) 2 (volume.restrict O)) ∧
        (∀ᵐ t ∂ν, (F t : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
          Chart.chartPullback I α (T t)) ∧
        (∀ᵐ t ∂ν, (T t) =ᵐ[volume.restrict O] fun y => S (t, y)) ∧
        ‖F‖ ≤ C * ‖S‖ := by
  obtain ⟨δ, χ, _hδ, _, hχ, hχc, _, hχone, hχs⟩ :=
    exists_smooth_cutoff_with_neighborhood hK hO hKO
  have hχK : ∀ y ∈ K, χ y = 1 := fun y hy =>
    hχone y (Metric.self_subset_cthickening K hy)
  obtain ⟨C, hC, hlift⟩ := exists_native_cutoff_forcing_lift g α hO hOc hOs
    hχ.continuous hχc hχs
  refine ⟨C, hC, ?_⟩
  intro Y _ ν _ S hS
  obtain ⟨F, T, hT, hF, he, hn⟩ := hlift ν S
  refine ⟨F, T, hT, hF, ?_, hn⟩
  filter_upwards [he, Measure.ae_ae_of_ae_prod hS] with t ht hSt
  filter_upwards [ht, hSt] with y hy hSy
  rw [hy]
  by_cases hyK : y ∈ K
  · rw [hχK y hyK, one_mul]
  · rw [hSy hyK, mul_zero]

omit [FiniteDimensional ℝ E] in
private lemma lp_matrix_flux_integral
    {μ : Measure (ℝ × Eucl)} [IsLocallyFiniteMeasure μ]
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (hA : ∀ i j, MemLp (A i j) ∞ μ)
    (D Q : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ)
    (hQ : ∀ j, Q j =ᵐ[μ] fun p => ∑ i, A i j p * D i p)
    {φ : ℝ × Eucl → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∑ j, ∫ p, Q j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) =
      ∑ i, ∑ j, ∫ p, A i j p * D i p *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ := by
  have hint i j : Integrable (fun p => A i j p * D i p *
      fderiv ℝ φ p (0, EuclideanSpace.single j 1)) μ :=
    ((hA i j).fun_mul (r := 2) (Lp.memLp _)).locallyIntegrable (by norm_num)
      |>.integrable_smul_right_of_hasCompactSupport
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hφc.fderiv_apply ℝ (0, EuclideanSpace.single j 1))
  calc
    _ = ∑ j, ∫ p, ∑ i, A i j p * D i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ := by
      apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      filter_upwards [hQ j] with p hp
      rw [hp, Finset.sum_mul]
    _ = ∑ j, ∑ i, ∫ p, A i j p * D i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ := by
      exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ (fun i _ => hint i j)
    _ = _ := Finset.sum_comm

private lemma exists_native_of_supported_chart_equation
    (g₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b r : ℝ} (hab : a < b) (har : a < r) (hrb : r ≤ b) {C : ℝ}
    (hb : ∀ t ∈ Icc a b, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (α : M) {O K : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hK : IsCompact K) (hKO : K ⊆ O)
    (hρ : MemLp (fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hrinv : MemLp (fun p : ℝ × Eucl => (densityOnEuclid (g p.1) α p.2)⁻¹) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hSc : MemLp (fun p : ℝ × Eucl =>
      Chart.chartPushedRaw I α (metricScalarAt (g p.1)) p.2) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hA : ∀ i j, MemLp (fun p : ℝ × Eucl => weightedInvGramOnEuclid (g p.1) α i j p.2)
      ∞ ((volume.restrict (Icc a b)).prod (volume.restrict O))) :
    let ν := volume.restrict (Icc a b)
    let μ := ν.prod (volume.restrict O)
    let R := (chartRestrictionLp g₀ α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g₀)
    let pt := projIcc a b hab.le
    let e := scalarMetricFamilyEnergy g₀ g hb
    ∃ Cv Cf : ℝ, 0 ≤ Cv ∧ 0 ≤ Cf ∧
      ∀ (W S : Lp ℝ 2 μ) (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
        (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
          (fun y => D i (t, y)) (fun y => W (t, y)) O) →
        (∀ᵐ p ∂μ, p.2 ∉ K → W p = 0) →
        (∀ᵐ p ∂μ, p.2 ∉ K → S p = 0) →
        (∀ i, ∀ᵐ p ∂μ, p.2 ∉ K → D i p = 0) →
        (W =ᵐ[(volume.restrict (Icc a r)).prod (volume.restrict O)] 0) →
        (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo a b ×ˢ O →
          (∫ p, densityOnEuclid (g p.1) α p.2 * W p * fderiv ℝ φ p (1, 0) ∂μ) =
            (∑ i, ∑ j, ∫ p, weightedInvGramOnEuclid (g p.1) α i j p.2 * D i p *
              fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) - ∫ p, S p * φ p ∂μ) →
        ∃ V : Lp (TensorH1Compl g₀ 0 0) 2 ν,
        ∃ F : Lp (Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) 2 ν,
          ‖V‖ ≤ Cv * (‖W‖ + ∑ i, ‖D i‖) ∧ ‖F‖ ≤ Cf * (‖S‖ + ‖W‖) ∧
          (∀ᵐ t ∂ν, (R (V t) : Eucl → ℝ) =ᵐ[volume.restrict O] fun y => W (t, y)) ∧
          (∀ i, ∀ᵐ t ∂ν, (scalarChartPartial g₀ α hO hOc hOs i (V t) : Eucl → ℝ)
            =ᵐ[volume.restrict O] fun y => D i (t, y)) ∧
          ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
            let z := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
            let Pψ := fun t => ∫ x, scalarH1ToL2 g₀ (V t) x * ψ x
              ∂riemannianVolumeMeasure I M (g (pt t))
            let Qψ := fun t => (∫ x, F t x * ψ x
              ∂riemannianVolumeMeasure I M (g (pt t))) - e (pt t) (V t) z -
              ∫ x, metricScalarAt (g (pt t)) x * scalarH1ToL2 g₀ (V t) x * ψ x
                ∂riemannianVolumeMeasure I M (g (pt t))
            ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η b = 0 →
              Integrable (fun t => deriv η t * Pψ t + η t * Qψ t) ν ∧
              (∫ t, deriv η t * Pψ t + η t * Qψ t ∂ν) = 0 := by
  classical
  intro ν μ R pt e
  obtain ⟨Cv, hCv, hlift⟩ := exists_native_supported_time_lift g₀ α hO hOc hOs hK hKO
  obtain ⟨Cf₀, hCf₀, hforce⟩ := exists_native_supported_forcing_lift g₀ α hO hOc hOs hK hKO
  let Csum := ‖scalarLpMultiplier hrinv‖ + ‖scalarLpMultiplier hSc‖
  let Cf := Cf₀ * Csum
  have hCsum : 0 ≤ Csum := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨Cv, Cf, hCv, mul_nonneg hCf₀ hCsum, ?_⟩
  intro W S D hD hWs hSs hDs hzero hweak
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (volume.restrict O)) := Lp.SecondCountableTopology
  obtain ⟨V, P, hPraw, hV, hP, hVn⟩ := hlift ν W D hD hWs
  let T₀ := scalarLpMultiplier hrinv S + scalarLpMultiplier hSc W
  have hT₀ : T₀ =ᵐ[μ] fun p => (densityOnEuclid (g p.1) α p.2)⁻¹ * S p +
      Chart.chartPushedRaw I α (metricScalarAt (g p.1)) p.2 * W p := by
    filter_upwards [Lp.coeFn_add (scalarLpMultiplier hrinv S) (scalarLpMultiplier hSc W),
      scalarLpMultiplier_coeFn hrinv S, scalarLpMultiplier_coeFn hSc W] with p ha hr hs
    exact ha.trans (congrArg₂ (· + ·) hr hs)
  have hT₀s : ∀ᵐ p ∂μ, p.2 ∉ K → T₀ p = 0 := by
    filter_upwards [hT₀, hWs, hSs] with p ht hw hs
    intro hp
    rw [ht, hw hp, hs hp, mul_zero, mul_zero, add_zero]
  obtain ⟨F, T, hTraw, hF, hT, hFn⟩ := hforce ν T₀ hT₀s
  have hFn' : ‖F‖ ≤ Cf * (‖S‖ + ‖W‖) := by
    have hn : ‖T₀‖ ≤ ‖scalarLpMultiplier hrinv‖ * ‖S‖ +
        ‖scalarLpMultiplier hSc‖ * ‖W‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((scalarLpMultiplier hrinv).le_opNorm S) ((scalarLpMultiplier hSc).le_opNorm W))
    have hlin : ‖T₀‖ ≤ Csum * (‖S‖ + ‖W‖) := by
      dsimp only [Csum]
      nlinarith only [hn, mul_nonneg (norm_nonneg (scalarLpMultiplier hrinv)) (norm_nonneg W),
        mul_nonneg (norm_nonneg (scalarLpMultiplier hSc)) (norm_nonneg S)]
    exact hFn.trans ((mul_le_mul_of_nonneg_left hlin hCf₀).trans_eq (mul_assoc _ _ _).symm)
  let Dc := fun i => Lp.curry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (D i)
  have hDc (i) := Lp.curry_coeFn (𝕜 := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (D i)
  have hPD : ∀ᵐ t ∂ν, ∀ i, DeGiorgi.HasWeakPartialDeriv i (Dc i t) (P t) O := by
    filter_upwards [ae_all_iff.2 hD, hP, ae_all_iff.2 hDc] with t ht hp hd
    intro i
    exact (ht i).congr_ae hp.symm (hd i).symm
  have hRV : ∀ᵐ t ∂ν, (R (V t) : Eucl → ℝ) =ᵐ[volume.restrict O]
      fun y => W (t, y) := by
    filter_upwards [hV, hP] with t ht hp
    exact (restriction_of_native_chart_lift g₀ α hO hOc hOs (V t) ht).trans hp
  have hDV (i) : ∀ᵐ t ∂ν,
      (scalarChartPartial g₀ α hO hOc hOs i (V t) : Eucl → ℝ) =ᵐ[volume.restrict O]
        fun y => D i (t, y) := by
    filter_upwards [hPD, hV, hDc i] with t hd hv hc
    have hr := restriction_of_native_chart_lift g₀ α hO hOc hOs (V t) hv
    have he := scalarChartPartial_eq_of_hasWeakPartialDeriv g₀ α hO hOc hOs (V t) i
      (Dc i t) ((hd i).congr_ae hr.symm EventuallyEq.rfl)
    rw [← he]
    exact hc
  refine ⟨V, F, hVn, hFn', hRV, hDV, ?_⟩
  let Mass := scalarLpMultiplier hρ W
  have hMass := scalarLpMultiplier_coeFn hρ W
  let Q := fun j => ∑ i, scalarLpMultiplier (hA i j) (D i)
  have hQ (j) : Q j =ᵐ[μ] fun p => ∑ i,
      weightedInvGramOnEuclid (g p.1) α i j p.2 * D i p := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => scalarLpMultiplier (hA i j) (D i)),
      ae_all_iff.2 (fun i => scalarLpMultiplier_coeFn (hA i j) (D i))] with p hs hp
    exact hs.trans (Finset.sum_congr rfl fun i _ => hp i)
  have hMs : ∀ᵐ p ∂μ, p.2 ∉ K → Mass p = 0 := by
    filter_upwards [hMass, hWs] with p hm hw
    intro hp
    rw [hm, hw hp, mul_zero]
  have hQs (j) : ∀ᵐ p ∂μ, p.2 ∉ K → Q j p = 0 := by
    filter_upwards [hQ j, ae_all_iff.2 hDs] with p hq hd
    intro hp
    rw [hq]
    exact Finset.sum_eq_zero fun i _ => by rw [hd i hp, mul_zero]
  have hle : (volume.restrict (Icc a r)).prod (volume.restrict O) ≤ μ :=
    Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl hrb) le_rfl) le_rfl
  have hMzero : Mass =ᵐ[(volume.restrict (Icc a r)).prod (volume.restrict O)] 0 := by
    filter_upwards [ae_mono hle hMass, hzero] with p hm hz
    change Mass p = 0
    rw [hm, hz]
    exact mul_zero _
  have hMraw : ∀ᵐ t ∂ν, (fun y => Mass (t, y)) =ᵐ[volume.restrict O]
      fun y => densityOnEuclid (g t) α y * P t y := by
    filter_upwards [Measure.ae_ae_of_ae_prod hMass, hP] with t hm hp
    filter_upwards [hm, hp] with y hmy hpy
    rw [hmy, hpy]
  have hSraw : ∀ᵐ t ∂ν, (fun y => S (t, y)) =ᵐ[volume.restrict O] fun y =>
      densityOnEuclid (g t) α y *
        (T t y - Chart.chartPushedRaw I α (metricScalarAt (g t)) y * P t y) := by
    filter_upwards [hT, hP, Measure.ae_ae_of_ae_prod hT₀] with t ht hp ht₀
    filter_upwards [ht, hp, ht₀, ae_restrict_mem hO.measurableSet] with y hty hpy hty₀ hy
    have hne := (densityOnEuclid_pos (g t) α (hOs (subset_closure hy))).ne'
    rw [hty, hpy, hty₀]
    field_simp
    ring
  have hQraw : ∀ᵐ t ∂ν, ∀ j, (fun y => Q j (t, y)) =ᵐ[volume.restrict O] fun y =>
      ∑ i, weightedInvGramOnEuclid (g t) α i j y * Dc i t y := by
    filter_upwards [ae_all_iff.2 (fun j => Measure.ae_ae_of_ae_prod (hQ j)),
      ae_all_iff.2 hDc] with t hq hd
    intro j
    filter_upwards [hq j, ae_all_iff.2 hd] with y hqy hdy
    rw [hqy]
    exact Finset.sum_congr rfl fun i _ => by rw [hdy i]
  apply native_boundary_of_localized_chart_equation g₀ g hab har hrb hb α hO hOc hOs
    hK hKO V F P T (fun i t => Dc i t) Mass S Q
    (Eventually.of_forall fun t => ⟨(hPraw t).1, (hPraw t).2.1, (hPraw t).2.2.1,
      (hPraw t).2.2.2, hTraw t⟩) hV hF hPD hMraw hSraw hQraw hMs hSs hQs hMzero
  intro φ hφ hφc hφs
  calc
    _ = ∫ p, densityOnEuclid (g p.1) α p.2 * W p * fderiv ℝ φ p (1, 0) ∂μ :=
      integral_congr_ae (hMass.mono fun p hp => congrArg (· * fderiv ℝ φ p (1, 0)) hp)
    _ = _ := (hweak φ hφ hφc hφs).trans (by
      rw [lp_matrix_flux_integral (fun i j p => weightedInvGramOnEuclid (g p.1) α i j p.2)
        hA D Q hQ hφ hφc])

private lemma square_sum_with_scalar_le {ι : Type*} [Fintype ι]
    (x : ℝ) (f : ι → ℝ) :
    (x + ∑ i, f i) ^ 2 ≤ (Fintype.card ι + 1 : ℝ) * (x ^ 2 + ∑ i, f i ^ 2) := by
  classical
  let v : Option ι → ℝ | none => x | some i => f i
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Option ι => (1 : ℝ)) v
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.sum_option, Fintype.card_option, Nat.cast_add, Nat.cast_one, v] using hh

private lemma native_lift_square_bound {ι : Type*} [Fintype ι]
    {Cv Cf v f w s : ℝ} {d : ι → ℝ}
    (hv : 0 ≤ v) (hf : 0 ≤ f)
    (hvn : v ≤ Cv * (w + ∑ i, d i)) (hfn : f ≤ Cf * (s + w)) :
    v ^ 2 + f ^ 2 ≤ (Cv ^ 2 * (Fintype.card ι + 1) + 2 * Cf ^ 2) *
      (w ^ 2 + (∑ i, d i ^ 2) + s ^ 2) := by
  have hv₂ := pow_le_pow_left₀ hv hvn 2
  have hf₂ := pow_le_pow_left₀ hf hfn 2
  rw [mul_pow] at hv₂ hf₂
  have hsum := mul_le_mul_of_nonneg_left (square_sum_with_scalar_le w d) (sq_nonneg Cv)
  have hfSum : (s + w) ^ 2 ≤ 2 * (s ^ 2 + w ^ 2) := by nlinarith [sq_nonneg (s - w)]
  have hfSum' := mul_le_mul_of_nonneg_left hfSum (sq_nonneg Cf)
  have hsum0 : 0 ≤ ∑ i, d i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcross₁ := mul_nonneg (mul_nonneg (sq_nonneg Cv)
    (by positivity : (0 : ℝ) ≤ Fintype.card ι + 1)) (sq_nonneg s)
  have hcross₂ := mul_nonneg (sq_nonneg Cf) hsum0
  nlinarith only [hv₂, hf₂, hsum, hfSum', hcross₁, hcross₂]

private lemma compact_multiplier_product_smooth
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Ω : Set Z} (hΩ : IsOpen Ω) {a χ : Z → ℝ}
    (ha : ContDiffOn ℝ ∞ a Ω) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Ω) :
    ContDiff ℝ ∞ (fun x => a x * χ x) ∧ HasCompactSupport (fun x => a x * χ x) ∧
      tsupport (fun x => a x * χ x) ⊆ tsupport χ := by
  refine ⟨?_, hχc.mul_left, tsupport_mul_subset_right⟩
  exact (ha.mul hχ.contDiffOn).contDiff_of_tsupport_subset hΩ
    (tsupport_mul_subset_right.trans hχs)

omit [FiniteDimensional ℝ E] in
private lemma localized_spatial_derivatives
    {ν : Measure ℝ} {O K : Set Eucl} (hO : IsOpen O)
    {χ : ℝ × Eucl → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ univ ×ˢ K)
    (W : Lp ℝ 2 (ν.prod (volume.restrict O)))
    (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 (ν.prod (volume.restrict O)))
    (hD : ∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
      (fun y => D i (t, y)) (fun y => W (t, y)) O) :
    ∃ Wχ : Lp ℝ 2 (ν.prod (volume.restrict O)),
    ∃ Dχ : Fin (Module.finrank ℝ E) → Lp ℝ 2 (ν.prod (volume.restrict O)),
      (Wχ =ᵐ[ν.prod (volume.restrict O)] fun p => χ p * W p) ∧
      (∀ i, Dχ i =ᵐ[ν.prod (volume.restrict O)] fun p =>
        χ p * D i p + fderiv ℝ χ p (0, EuclideanSpace.single i 1) * W p) ∧
      (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
        (fun y => Dχ i (t, y)) (fun y => Wχ (t, y)) O) ∧
      (∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → Wχ p = 0) ∧
      (∀ i, ∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → Dχ i p = 0) ∧
      ‖Wχ‖ ≤ (eLpNorm χ ∞ (ν.prod (volume.restrict O))).toReal * ‖W‖ ∧
      (∀ i, ‖Dχ i‖ ≤ (eLpNorm χ ∞ (ν.prod (volume.restrict O))).toReal * ‖D i‖ +
        (eLpNorm (fun p => fderiv ℝ χ p (0, EuclideanSpace.single i 1)) ∞
          (ν.prod (volume.restrict O))).toReal * ‖W‖) := by
  classical
  let μ := ν.prod (volume.restrict O)
  have hc : MemLp χ ∞ μ := hχ.continuous.memLp_top_of_hasCompactSupport hχc μ
  have hdχ (i) : ContDiff ℝ ∞ (fun p => fderiv ℝ χ p (0, EuclideanSpace.single i 1)) :=
    (hχ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hdc (i) : MemLp (fun p => fderiv ℝ χ p (0, EuclideanSpace.single i 1)) ∞ μ :=
    (hdχ i).continuous.memLp_top_of_hasCompactSupport
      (hχc.fderiv_apply ℝ (0, EuclideanSpace.single i 1)) μ
  have hpoint (i) (p : ℝ × Eucl) :
      fderiv ℝ (fun y => χ (p.1, y)) p.2 (EuclideanSpace.single i 1) =
        fderiv ℝ χ p (0, EuclideanSpace.single i 1) :=
    fderiv_spatial_eq_joint isOpen_univ hχ.contDiffOn (mem_univ p) _
  have hdc' (i) : MemLp (fun p => fderiv ℝ (fun y => χ (p.1, y)) p.2
      (EuclideanSpace.single i 1)) ∞ μ := by
    simpa only [hpoint] using hdc i
  let Wχ := scalarLpMultiplier hc W
  have hWχ := scalarLpMultiplier_coeFn hc W
  have hex (i) := exists_lp_product_weakPartial (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hO i W (D i) hc (hdc' i)
    (Eventually.of_forall fun t =>
      (hχ.comp (contDiff_const.prodMk contDiff_id)).contDiffOn.of_le (by simp)) (hD i)
  choose Dχ hDχ hDχweak using hex
  have hformula (i) : Dχ i =ᵐ[μ] fun p => χ p * D i p +
      fderiv ℝ χ p (0, EuclideanSpace.single i 1) * W p := by
    simpa only [hpoint] using hDχ i
  refine ⟨Wχ, Dχ, hWχ, hformula, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    filter_upwards [hDχweak i, Measure.ae_ae_of_ae_prod hWχ] with t ht he
    exact ht.congr_ae (EventuallyEq.symm he) EventuallyEq.rfl
  · filter_upwards [hWχ] with p hp
    intro hn
    have hnχ : p ∉ tsupport χ := fun hm => hn (hχs hm).2
    rw [hp, image_eq_zero_of_notMem_tsupport hnχ, zero_mul]
  · intro i
    filter_upwards [hformula i] with p hp
    intro hn
    have hnχ : p ∉ tsupport χ := fun hm => hn (hχs hm).2
    rw [hp, image_eq_zero_of_notMem_tsupport hnχ, fderiv_of_notMem_tsupport ℝ hnχ]
    simp
  · have he : Wχ = hc.toLp χ • W := rfl
    rw [he]
    have hn := Lp.norm_smul_le (r := 2) (hc.toLp χ) W
    simpa only [Lp.norm_toLp] using hn
  · intro i
    let data : Bool → Lp ℝ 2 μ | false => D i | true => W
    let coeff : Bool → ℝ × Eucl → ℝ
      | false => χ
      | true => fun p => fderiv ℝ χ p (0, EuclideanSpace.single i 1)
    let bounds : Bool → ℝ
      | false => (eLpNorm χ ∞ μ).toReal
      | true => (eLpNorm (fun p => fderiv ℝ χ p (0, EuclideanSpace.single i 1)) ∞ μ).toReal
    have hcoeff (b) : MemLp (coeff b) ∞ μ := by
      cases b
      · exact hc
      · exact hdc i
    have hbound (b) : ∀ᵐ p ∂μ, ‖coeff b p‖ ≤ bounds b := by
      cases b
      · exact memLp_top_ae_norm_bound hc
      · exact memLp_top_ae_norm_bound (hdc i)
    have hsum : Dχ i =ᵐ[μ] fun p => ∑ b, coeff b p * data b p := by
      simpa only [Fintype.sum_bool, coeff, data, add_comm] using hformula i
    have hn := norm_varying_coefficient_sum_le coeff hcoeff bounds hbound data (Dχ i) hsum
    simpa only [Fintype.sum_bool, bounds, data, add_comm] using hn

omit [FiniteDimensional ℝ E] in
private lemma exists_localized_weighted_source
    {ν : Measure ℝ} {O K : Set Eucl} {Ω : Set (ℝ × Eucl)} (hΩ : IsOpen Ω)
    {ρ χ : ℝ × Eucl → ℝ}
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω)
    (hχK : tsupport χ ⊆ univ ×ˢ K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (W S : Lp ℝ 2 (ν.prod (volume.restrict O)))
        (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 (ν.prod (volume.restrict O))),
      ∃ Sχ : Lp ℝ 2 (ν.prod (volume.restrict O)),
        (Sχ =ᵐ[ν.prod (volume.restrict O)] fun p => χ p * S p +
          ρ p * fderiv ℝ χ p (1, 0) * W p -
          ∑ i, ∑ j, (A i j p * fderiv ℝ χ p (0, EuclideanSpace.single j 1) * D i p +
            A i j p * fderiv ℝ χ p (0, EuclideanSpace.single i 1) * D j p +
            fderiv ℝ (fun q => A i j q * fderiv ℝ χ q (0, EuclideanSpace.single i 1))
              p (0, EuclideanSpace.single j 1) * W p)) ∧
        (∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → Sχ p = 0) ∧
        ‖Sχ‖ ≤ C * (‖S‖ + ‖W‖ + ∑ i, ‖D i‖) := by
  classical
  let μ := ν.prod (volume.restrict O)
  have hdχ (v : ℝ × Eucl) : ContDiff ℝ ∞ (fun p => fderiv ℝ χ p v) :=
    (hχ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hprod (a : ℝ × Eucl → ℝ) (ha : ContDiffOn ℝ ∞ a Ω) (v : ℝ × Eucl) :=
    compact_multiplier_product_smooth hΩ ha (hdχ v) (hχc.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hχΩ)
  have hprodSupport (a : ℝ × Eucl → ℝ) (v : ℝ × Eucl) :
      tsupport (fun p => a p * fderiv ℝ χ p v) ⊆ tsupport χ :=
    tsupport_mul_subset_right.trans (tsupport_fderiv_apply_subset ℝ v)
  let c₁ := fun p => ρ p * fderiv ℝ χ p (1, 0)
  let aa := fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
    fun p => A ij.1 ij.2 p * fderiv ℝ χ p (0, EuclideanSpace.single ij.2 1)
  let bb := fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
    fun p => A ij.1 ij.2 p * fderiv ℝ χ p (0, EuclideanSpace.single ij.1 1)
  let cc := fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
    fun p => fderiv ℝ (bb ij) p (0, EuclideanSpace.single ij.2 1)
  have hc₀ : MemLp χ ∞ μ := hχ.continuous.memLp_top_of_hasCompactSupport hχc μ
  have hc₁ : MemLp c₁ ∞ μ :=
    (hprod ρ hρ (1, 0)).1.continuous.memLp_top_of_hasCompactSupport
      (hprod ρ hρ (1, 0)).2.1 μ
  have haa (ij) : MemLp (aa ij) ∞ μ := by
    have hh := hprod (A ij.1 ij.2) (hA ij.1 ij.2) (0, EuclideanSpace.single ij.2 1)
    exact hh.1.continuous.memLp_top_of_hasCompactSupport hh.2.1 μ
  have hbb (ij) : MemLp (bb ij) ∞ μ := by
    have hh := hprod (A ij.1 ij.2) (hA ij.1 ij.2) (0, EuclideanSpace.single ij.1 1)
    exact hh.1.continuous.memLp_top_of_hasCompactSupport hh.2.1 μ
  have hcc (ij) : MemLp (cc ij) ∞ μ := by
    have hh := hprod (A ij.1 ij.2) (hA ij.1 ij.2) (0, EuclideanSpace.single ij.1 1)
    have hd : ContDiff ℝ ∞ (cc ij) :=
      (hh.1.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
    exact hd.continuous.memLp_top_of_hasCompactSupport
      (hh.2.1.fderiv_apply ℝ (0, EuclideanSpace.single ij.2 1)) μ
  let C := ‖scalarLpMultiplier hc₀‖ + ‖scalarLpMultiplier hc₁‖ +
    ∑ ij, (‖scalarLpMultiplier (haa ij)‖ + ‖scalarLpMultiplier (hbb ij)‖ +
      ‖scalarLpMultiplier (hcc ij)‖)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, ?_⟩
  intro W S D
  obtain ⟨Sχ, hSχ, hn⟩ := localized_source_lp_bound hc₀ hc₁ haa hbb hcc S W
    (fun ij => D ij.1) (fun ij => D ij.2)
  have hformula : Sχ =ᵐ[μ] fun p => χ p * S p + ρ p * fderiv ℝ χ p (1, 0) * W p -
      ∑ i, ∑ j, (A i j p * fderiv ℝ χ p (0, EuclideanSpace.single j 1) * D i p +
        A i j p * fderiv ℝ χ p (0, EuclideanSpace.single i 1) * D j p +
        fderiv ℝ (fun q => A i j q * fderiv ℝ χ q (0, EuclideanSpace.single i 1))
          p (0, EuclideanSpace.single j 1) * W p) := by
    simpa only [Fintype.sum_prod_type, c₁, aa, bb, cc] using hSχ
  refine ⟨Sχ, hformula, ?_, ?_⟩
  · filter_upwards [hSχ] with p hp
    intro hnot
    have hnχ : p ∉ tsupport χ := fun hh => hnot (hχK hh).2
    have hc₁zero : c₁ p = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hnχ (hprodSupport ρ (1, 0) hh))
    have haazero (ij) : aa ij p = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hnχ (hprodSupport (A ij.1 ij.2) (0, EuclideanSpace.single ij.2 1) hh))
    have hbbzero (ij) : bb ij p = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hnχ (hprodSupport (A ij.1 ij.2) (0, EuclideanSpace.single ij.1 1) hh))
    have hcczero (ij) : cc ij p = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hnχ (hprodSupport (A ij.1 ij.2) (0, EuclideanSpace.single ij.1 1)
        (tsupport_fderiv_apply_subset ℝ (0, EuclideanSpace.single ij.2 1) hh)))
    rw [hp, image_eq_zero_of_notMem_tsupport hnχ, hc₁zero]
    simp only [haazero, hbbzero, hcczero, zero_mul, add_zero, Finset.sum_const_zero, sub_zero]
  · let B := ‖S‖ + ‖W‖ + ∑ i, ‖D i‖
    have hsum0 : 0 ≤ ∑ i, ‖D i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hSB : ‖S‖ ≤ B := by dsimp [B]; linarith [norm_nonneg W]
    have hWB : ‖W‖ ≤ B := by dsimp [B]; linarith [norm_nonneg S]
    have hDB (i) : ‖D i‖ ≤ B := by
      have hh : ‖D i‖ ≤ ∑ j, ‖D j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      exact hh.trans (by dsimp [B]; linarith [norm_nonneg S, norm_nonneg W])
    calc
      _ ≤ ‖scalarLpMultiplier hc₀‖ * ‖S‖ + ‖scalarLpMultiplier hc₁‖ * ‖W‖ +
          ∑ ij, (‖scalarLpMultiplier (haa ij)‖ * ‖D ij.1‖ +
            ‖scalarLpMultiplier (hbb ij)‖ * ‖D ij.2‖ +
            ‖scalarLpMultiplier (hcc ij)‖ * ‖W‖) := hn
      _ ≤ ‖scalarLpMultiplier hc₀‖ * B + ‖scalarLpMultiplier hc₁‖ * B +
          ∑ ij, (‖scalarLpMultiplier (haa ij)‖ * B +
            ‖scalarLpMultiplier (hbb ij)‖ * B + ‖scalarLpMultiplier (hcc ij)‖ * B) := by
        apply add_le_add
        · exact add_le_add (mul_le_mul_of_nonneg_left hSB (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hWB (norm_nonneg _))
        · apply Finset.sum_le_sum
          intro ij _
          exact add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left (hDB ij.1) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hDB ij.2) (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left hWB (norm_nonneg _))
      _ = C * B := by
        dsimp only [C]
        rw [add_mul, add_mul, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun ij _ => by ring

omit [FiniteDimensional ℝ E] in
private lemma exists_localized_chart_packet
    {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {O K : Set Eucl} (hO : IsOpen O)
    {J : Set ℝ} (hJ : IsOpen J) {ρ χ : ℝ × Eucl → ℝ}
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ (J ×ˢ O))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) (J ×ˢ O))
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ J ×ˢ O) (hχK : tsupport χ ⊆ univ ×ˢ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W S : Lp ℝ 2 (ν.prod (volume.restrict O)))
      (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 (ν.prod (volume.restrict O))),
      (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
        (fun y => D i (t, y)) (fun y => W (t, y)) O) →
      (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ J ×ˢ O →
        (∫ p, ρ p * W p * fderiv ℝ φ p (1, 0) ∂ν.prod (volume.restrict O)) =
          (∑ i, ∑ j, ∫ p, A i j p * D i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂ν.prod (volume.restrict O)) - ∫ p, S p * φ p ∂ν.prod (volume.restrict O)) →
      ∃ Wχ Sχ : Lp ℝ 2 (ν.prod (volume.restrict O)),
      ∃ Dχ : Fin (Module.finrank ℝ E) → Lp ℝ 2 (ν.prod (volume.restrict O)),
        (Wχ =ᵐ[ν.prod (volume.restrict O)] fun p => χ p * W p) ∧
        (∀ i, Dχ i =ᵐ[ν.prod (volume.restrict O)] fun p =>
          χ p * D i p + fderiv ℝ χ p (0, EuclideanSpace.single i 1) * W p) ∧
        (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
          (fun y => Dχ i (t, y)) (fun y => Wχ (t, y)) O) ∧
        (∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → Wχ p = 0) ∧
        (∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → Sχ p = 0) ∧
        (∀ i, ∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → Dχ i p = 0) ∧
        ‖Wχ‖ + (∑ i, ‖Dχ i‖) + ‖Sχ‖ ≤ C * (‖S‖ + ‖W‖ + ∑ i, ‖D i‖) ∧
        ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ J ×ˢ O →
          (∫ p, ρ p * Wχ p * fderiv ℝ φ p (1, 0) ∂ν.prod (volume.restrict O)) =
            (∑ i, ∑ j, ∫ p, A i j p * Dχ i p *
              fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν.prod (volume.restrict O)) -
            ∫ p, Sχ p * φ p ∂ν.prod (volume.restrict O) := by
  classical
  let μ := ν.prod (volume.restrict O)
  obtain ⟨Cs, hCs, hsource⟩ := exists_localized_weighted_source
    (ν := ν) (O := O) (hJ.prod hO) A hρ hA hχ hχc hχΩ hχK
  let C₀ := (eLpNorm χ ∞ μ).toReal
  let C₁ := fun i => (eLpNorm (fun p => fderiv ℝ χ p (0, EuclideanSpace.single i 1)) ∞ μ).toReal
  let Cd := C₀ + ∑ i, (C₀ + C₁ i)
  have hCd : 0 ≤ Cd := by positivity
  refine ⟨Cd + Cs, add_nonneg hCd hCs, ?_⟩
  intro W S D hD hweak
  obtain ⟨Wχ, Dχ, hWχ, hDχ, hDweak, hWsupport, hDsupport, hWn, hDn⟩ :=
    localized_spatial_derivatives hO hχ hχc hχK W D hD
  obtain ⟨Sχ, hSχ, hSsupport, hSn⟩ := hsource W S D
  refine ⟨Wχ, Sχ, Dχ, hWχ, hDχ, hDweak, hWsupport, hSsupport, hDsupport, ?_, ?_⟩
  · let B := ‖S‖ + ‖W‖ + ∑ i, ‖D i‖
    have hsum0 : 0 ≤ ∑ i, ‖D i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hWB : ‖W‖ ≤ B := by dsimp [B]; linarith [norm_nonneg S]
    have hDB (i) : ‖D i‖ ≤ B := by
      have hh : ‖D i‖ ≤ ∑ j, ‖D j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      exact hh.trans (by dsimp [B]; linarith [norm_nonneg S, norm_nonneg W])
    have hDn' (i) : ‖Dχ i‖ ≤ (C₀ + C₁ i) * B :=
      (hDn i).trans ((add_le_add
        (mul_le_mul_of_nonneg_left (hDB i) ENNReal.toReal_nonneg)
        (mul_le_mul_of_nonneg_left hWB ENNReal.toReal_nonneg)).trans_eq (add_mul _ _ _).symm)
    have hDsum : ∑ i, ‖Dχ i‖ ≤ (∑ i, (C₀ + C₁ i)) * B := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hDn' i
    have hWn' : ‖Wχ‖ ≤ C₀ * B :=
      hWn.trans (mul_le_mul_of_nonneg_left hWB ENNReal.toReal_nonneg)
    change _ ≤ (Cd + Cs) * B
    have hh := add_le_add (add_le_add hWn' hDsum) hSn
    dsimp only [Cd]
    nlinarith only [hh]
  · intro φ hφ hφc hφs
    have hspace (ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))
        (ψ : ℝ × Eucl → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
        (hψs : tsupport ψ ⊆ J ×ˢ O) :
        (∫ p, W p * fderiv ℝ ψ p (0, EuclideanSpace.single ij.2 1) ∂μ) =
          -∫ p, D ij.2 p * ψ p ∂μ :=
      integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
        ((Lp.memLp W).locallyIntegrable (by norm_num))
        ((Lp.memLp (D ij.2)).locallyIntegrable (by norm_num)) ij.2 (hD ij.2)
        ψ (hψ.of_le (by simp)) hψc (hψs.trans (prod_mono (subset_univ _) Subset.rfl))
    have hbase (ψ : ℝ × Eucl → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
        (hψs : tsupport ψ ⊆ J ×ˢ O) :
        (∫ p, ρ p * W p * fderiv ℝ ψ p (1, 0) ∂μ) =
          (∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
            ∫ p, A ij.1 ij.2 p * D ij.1 p *
              fderiv ℝ ψ p (0, EuclideanSpace.single ij.2 1) ∂μ) - ∫ p, S p * ψ p ∂μ := by
      simpa only [Fintype.sum_prod_type] using hweak ψ hψ hψc hψs
    have hh := localized_divergence_equation (hJ.prod hO) (1, 0)
      (fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
        (0, EuclideanSpace.single ij.1 1))
      (fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
        (0, EuclideanSpace.single ij.2 1))
      ((Lp.memLp W).locallyIntegrable (by norm_num))
      ((Lp.memLp S).locallyIntegrable (by norm_num))
      (fun ij => (Lp.memLp (D ij.1)).locallyIntegrable (by norm_num))
      (fun ij => (Lp.memLp (D ij.2)).locallyIntegrable (by norm_num))
      hρ (fun ij => hA ij.1 ij.2) hχ hspace hbase hφ hφc hφs
    simp only [Fintype.sum_prod_type] at hh
    have hmass : (∫ p, ρ p * Wχ p * fderiv ℝ φ p (1, 0) ∂μ) =
        ∫ p, ρ p * (χ p * W p) * fderiv ℝ φ p (1, 0) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hWχ] with p hp
      rw [hp]
    have hflux (i j) : (∫ p, A i j p * Dχ i p *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) =
        ∫ p, A i j p * (χ p * D i p +
          fderiv ℝ χ p (0, EuclideanSpace.single i 1) * W p) *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hDχ i] with p hp
      rw [hp]
    have hsourceEq := integral_congr_ae (hSχ.mono fun p hp => congrArg (· * φ p) hp)
    rw [hmass, hsourceEq]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => hflux i j
    rw [hsum]
    exact hh

private lemma localized_chart_hessian
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {T : RealTimeInterval}
    (hg : MetricFamilySmoothOn T g) {a b c d r : ℝ}
    (hab : a < b) (har : a < r) (hrb : r ≤ b)
    (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hKT : Icc a b ⊆ T.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc a b, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun z => (g z).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O K O₀ : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hK : IsCompact K) (hKO : K ⊆ O) (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O)
    {χ : ℝ × Eucl → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ Ioo a b ×ˢ O) (hχK : tsupport χ ⊆ univ ×ˢ K)
    (hχzero : ∀ p ∈ Icc a r ×ˢ O, χ p = 0)
    (hχone : ∀ p ∈ Icc c d ×ˢ O₀, χ p = 1 ∧ fderiv ℝ χ p = 0)
    (hρ : ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2)
      (Ioo a b ×ˢ O))
    (hA : ∀ i j, ContDiffOn ℝ ∞
      (fun p : ℝ × Eucl => weightedInvGramOnEuclid (g p.1) α i j p.2) (Ioo a b ×ˢ O))
    (hρb : MemLp (fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hrinv : MemLp (fun p : ℝ × Eucl => (densityOnEuclid (g p.1) α p.2)⁻¹) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hSc : MemLp (fun p : ℝ × Eucl =>
      Chart.chartPushedRaw I α (metricScalarAt (g p.1)) p.2) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hAb : ∀ i j, MemLp (fun p : ℝ × Eucl => weightedInvGramOnEuclid (g p.1) α i j p.2)
      ∞ ((volume.restrict (Icc a b)).prod (volume.restrict O))) :
    let ν := volume.restrict (Icc a b)
    let μ := ν.prod (volume.restrict O)
    let ν₀ := volume.restrict (Icc c d)
    let μ₀ := ν₀.prod (volume.restrict O₀)
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (W S : Lp ℝ 2 μ)
      (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
      (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
        (fun y => D i (t, y)) (fun y => W (t, y)) O) →
      (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ O →
        (∫ p, densityOnEuclid (g p.1) α p.2 * W p * fderiv ℝ φ p (1, 0) ∂μ) =
          (∑ i, ∑ j, ∫ p, weightedInvGramOnEuclid (g p.1) α i j p.2 * D i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) - ∫ p, S p * φ p ∂μ) →
      ∃ Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
        (∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤
          N * (‖S‖ ^ 2 + ‖W‖ ^ 2 + ∑ i, ‖D i‖ ^ 2) ∧
        ∀ i j, ∀ᵐ t ∂ν₀, DeGiorgi.HasWeakPartialDeriv j
          (fun y => Hess i j (t, y)) (fun y => D i (t, y)) O₀ := by
  classical
  intro ν μ ν₀ μ₀
  obtain ⟨Cl, hCl, hlocal⟩ := exists_localized_chart_packet (ν := ν) hO isOpen_Ioo
    (fun i j p => weightedInvGramOnEuclid (g p.1) α i j p.2) hρ hA hχ hχc hχΩ hχK
  obtain ⟨Cv, Cf, hCv, hCf, hlift⟩ := exists_native_of_supported_chart_equation
    g₀ g hab har hrb hb α hO hOc hOs hK hKO hρb hrinv hSc hAb
  obtain ⟨Nh, hNh, hsecond⟩ := scalarWeakBoundaryInteriorRegularity
    g₀ hg hab hKT hb hpde α hO hOc hOs hac hcd hdb hO₀ hO₀O
  let n := (Fintype.card (Fin (Module.finrank ℝ E)) + 1 : ℝ)
  let N := Nh * (Cv ^ 2 + Cf ^ 2) * Cl ^ 2 * (2 * n)
  have hn : 0 ≤ n := by positivity
  have hNh0 : 0 ≤ Nh := zero_le_one.trans hNh
  refine ⟨N, by positivity, ?_⟩
  intro W S D hD hweak
  obtain ⟨Wχ, Sχ, Dχ, hWχ, hDχ, hDweak, hWs, hSs, hDs, hnorm, heq⟩ :=
    hlocal W S D hD hweak
  have hle : (volume.restrict (Icc a r)).prod (volume.restrict O) ≤ μ :=
    Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl hrb) le_rfl) le_rfl
  have hzero : Wχ =ᵐ[(volume.restrict (Icc a r)).prod (volume.restrict O)] 0 := by
    filter_upwards [ae_mono hle hWχ,
      (Measure.ae_prod_iff_ae_ae ((isClosed_Icc.measurableSet.prod hO.measurableSet))).2
        (by filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with t ht
            filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
            exact ⟨ht, hy⟩)] with p hp hpΩ
    change Wχ p = 0
    rw [hp, hχzero p hpΩ, zero_mul]
  obtain ⟨V, F, hVn, hFn, _hV, hDV, hboundary⟩ :=
    hlift Wχ Sχ Dχ hDweak hWs hSs hDs hzero heq
  have hw := fun ψ hψ hψc η hη hηb => hboundary ψ hψ hψc η hη hηb
  have hw₀ : ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
      (hψc : HasCompactSupport ψ),
      let z := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
      let pt := projIcc a b hab.le
      let Pψ := fun t => ∫ x, scalarH1ToL2 g₀ (V t) x * ψ x
        ∂riemannianVolumeMeasure I M (g (pt t))
      let Qψ := fun t => (∫ x, F t x * ψ x
        ∂riemannianVolumeMeasure I M (g (pt t))) - scalarMetricFamilyEnergy g₀ g hb (pt t)
          (V t) z - ∫ x, metricScalarAt (g (pt t)) x * scalarH1ToL2 g₀ (V t) x * ψ x
            ∂riemannianVolumeMeasure I M (g (pt t))
      ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η b = 0 →
        Integrable (fun t => deriv η t * Pψ t + η t * Qψ t) ν ∧
        (∫ t, deriv η t * Pψ t + η t * Qψ t ∂ν) = -η a *
          ∫ x, (0 : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) x * ψ x
            ∂riemannianVolumeMeasure I M (g a) := by
    intro ψ hψ hψc z pt Pψ Qψ η hη hηb
    have hz : (∫ x, (0 : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) x * ψ x
        ∂riemannianVolumeMeasure I M (g a)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [(metric_volume_absolutelyContinuous g₀ (g a) (hb a ⟨le_rfl, hab.le⟩)).ae_eq
        (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := riemannianVolumeMeasure I M g₀))] with x hx
      simp only [hx, Pi.zero_apply, zero_mul]
    rw [hz, mul_zero]
    exact hw ψ hψ hψc η hη hηb
  obtain ⟨Hess, Dt, hbound, hHess, _⟩ := hsecond 0 F V hw₀
  refine ⟨Hess, ?_, ?_⟩
  · let B := ‖S‖ + ‖W‖ + ∑ i, ‖D i‖
    let Bχ := ‖Wχ‖ + (∑ i, ‖Dχ i‖) + ‖Sχ‖
    have hB0 : 0 ≤ B := by positivity
    have hBχ0 : 0 ≤ Bχ := by positivity
    have hv : ‖V‖ ≤ Cv * Bχ := hVn.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg Sχ)) hCv)
    have hf : ‖F‖ ≤ Cf * Bχ := hFn.trans (mul_le_mul_of_nonneg_left
      (by dsimp only [Bχ]; linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
        norm_nonneg (Dχ i))]) hCf)
    have hv2 := pow_le_pow_left₀ (norm_nonneg V) hv 2
    have hf2 := pow_le_pow_left₀ (norm_nonneg F) hf 2
    have hχ2 := pow_le_pow_left₀ hBχ0 hnorm 2
    have hsq := square_sum_with_scalar_le (‖S‖ + ‖W‖) (fun i => ‖D i‖)
    have hB2 : B ^ 2 ≤ (2 * n) * (‖S‖ ^ 2 + ‖W‖ ^ 2 + ∑ i, ‖D i‖ ^ 2) := by
      have hsquares : 0 ≤ ∑ i, ‖D i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hscalar : (‖S‖ + ‖W‖) ^ 2 ≤ 2 * (‖S‖ ^ 2 + ‖W‖ ^ 2) := by
        nlinarith [sq_nonneg (‖S‖ - ‖W‖)]
      have htmp := mul_le_mul_of_nonneg_left hscalar hn
      dsimp only [B, n] at *
      nlinarith only [hsq, htmp, mul_nonneg hn hsquares]
    have hVF : ‖V‖ ^ 2 + ‖F‖ ^ 2 ≤ (Cv ^ 2 + Cf ^ 2) * Bχ ^ 2 := by
      nlinarith only [hv2, hf2]
    have hVF' := hVF.trans (mul_le_mul_of_nonneg_left hχ2 (by positivity))
    have hVF'' : ‖V‖ ^ 2 + ‖F‖ ^ 2 ≤
        (Cv ^ 2 + Cf ^ 2) * Cl ^ 2 * (2 * n) *
          (‖S‖ ^ 2 + ‖W‖ ^ 2 + ∑ i, ‖D i‖ ^ 2) := hVF'.trans (by
      have hh := mul_le_mul_of_nonneg_left hB2
        (show 0 ≤ (Cv ^ 2 + Cf ^ 2) * Cl ^ 2 by positivity)
      dsimp only [B] at hh
      nlinarith only [hh])
    have hh := mul_le_mul_of_nonneg_left hVF'' hNh0
    dsimp only [N]
    nlinarith only [hbound, hh, sq_nonneg ‖Dt‖]
  · intro i j
    have ht : ν₀ ≤ ν := Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl
    have hx : volume.restrict O₀ ≤ volume.restrict O :=
      Measure.restrict_mono (subset_closure.trans hO₀O) le_rfl
    have huncurry := Lp.uncurry_compLpL_coeFn (𝕜 := ℝ)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (scalarChartPartial g₀ α hO hOc hOs i) V
    filter_upwards [hHess i j, ae_mono ht huncurry, ae_mono ht (hDV i),
      ae_mono ht (Measure.ae_ae_of_ae_prod (hDχ i)), ae_restrict_mem isClosed_Icc.measurableSet]
      with t hh hu hv hd htc
    have he : (fun y =>
        (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          ((scalarChartPartial g₀ α hO hOc hOs i).compLpL 2 ν V)) (t, y))
        =ᵐ[volume.restrict O₀] fun y => D i (t, y) := by
      filter_upwards [ae_mono hx hu, ae_mono hx hv, ae_mono hx hd,
        ae_restrict_mem hO₀.measurableSet] with y hyu hyv hyd hy
      rw [hyu, hyv, hyd, (hχone (t, y) ⟨htc, hy⟩).1,
        (hχone (t, y) ⟨htc, hy⟩).2]
      simp
    exact hh.congr_ae he EventuallyEq.rfl
private lemma compact_smooth_cutoff_flat
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {K Ω : Set Z} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ χ : Z → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      ∀ z ∈ K, χ z = 1 ∧ fderiv ℝ χ z = 0 := by
  obtain ⟨V, hV, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hK hΩ hKΩ
  obtain ⟨U, hU, hKU, hUV, _⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨χ, hχ, _, hχs, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV isClosed_closure hUV
  have hs : tsupport χ = closure V := by rw [tsupport, hχs]
  refine ⟨χ, hχ, ?_, hs ▸ hVΩ, ?_⟩
  · change IsCompact (tsupport χ)
    rwa [hs]
  intro z hz
  have he : χ =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
    filter_upwards [hU.mem_nhds (hKU hz)] with y hy
    exact (hχone y).mp (subset_closure hy)
  exact ⟨he.self_of_nhds, by simpa only [fderiv_fun_const, Pi.zero_apply] using he.fderiv_eq⟩

omit [FiniteDimensional ℝ E] in
private lemma spacetime_interior_cutoff {a b c d : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b)
    {O O₀ : Set Eucl} (hO : IsOpen O) (hO₀c : IsCompact (closure O₀))
    (hO₀O : closure O₀ ⊆ O) :
    ∃ r : ℝ, a < r ∧ r ≤ b ∧
    ∃ K : Set Eucl, IsCompact K ∧ K ⊆ O ∧
    ∃ χ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ioo a b ×ˢ O ∧ tsupport χ ⊆ univ ×ˢ K ∧
      (∀ p ∈ Icc a r ×ˢ O, χ p = 0) ∧
      ∀ p ∈ Icc c d ×ˢ O₀, χ p = 1 ∧ fderiv ℝ χ p = 0 := by
  let r := (a + c) / 2
  have har : a < r := by dsimp [r]; linarith
  have hrc : r < c := by dsimp [r]; linarith
  obtain ⟨χ, hχ, hχc, hχs, hχone⟩ := compact_smooth_cutoff_flat
    (isCompact_Icc.prod hO₀c) (isOpen_Ioo.prod hO)
    (prod_mono (show Icc c d ⊆ Ioo r b from fun t ht => ⟨hrc.trans_le ht.1,
      ht.2.trans_lt hdb⟩) hO₀O)
  let K := Prod.snd '' tsupport χ
  refine ⟨r, har, (hrc.trans (hcd.trans hdb)).le, K,
    hχc.isCompact.image continuous_snd, ?_, χ, hχ, hχc, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨p, hp, rfl⟩
    exact (hχs hp).2
  · exact hχs.trans (prod_mono (Ioo_subset_Ioo har.le le_rfl) Subset.rfl)
  · intro p hp
    exact ⟨mem_univ _, ⟨p, hp, rfl⟩⟩
  · intro p hp
    exact image_eq_zero_of_notMem_tsupport (fun hm =>
      (not_lt_of_ge hp.1.2) (hχs hm).1.1)
  · intro p hp
    exact hχone p ⟨hp.1, subset_closure hp.2⟩
private lemma commutator_norm_majorant {X ι : Type*} [NormedAddCommGroup X] [Fintype ι]
    (ca cb : ι → ι → ℝ) (cr ct : ℝ)
    (hca : ∀ i j, 0 ≤ ca i j) (hcb : ∀ i j, 0 ≤ cb i j) (hcr : 0 ≤ cr) (hct : 0 ≤ ct)
    (S F U Dt : X) (DU : ι → X) (Hess : ι → ι → X)
    (hn : ‖S‖ ≤ ‖F‖ + (∑ i, ∑ j, (ca i j * ‖Hess i j‖ + cb i j * ‖DU i‖)) +
      cr * ‖Dt‖ + ct * ‖U‖) :
    ‖S‖ ≤ (1 + (∑ i, ∑ j, (ca i j + cb i j)) + cr + ct) *
      (‖F‖ + ‖U‖ + ‖Dt‖ + ∑ i, ‖DU i‖ + ∑ i, ∑ j, ‖Hess i j‖) := by
  classical
  let B := ‖F‖ + ‖U‖ + ‖Dt‖ + ∑ i, ‖DU i‖ + ∑ i, ∑ j, ‖Hess i j‖
  have hDU0 : 0 ≤ ∑ i, ‖DU i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hH0 : 0 ≤ ∑ i, ∑ j, ‖Hess i j‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hUle : ‖U‖ ≤ B := by dsimp [B]; linarith [norm_nonneg F, norm_nonneg Dt]
  have hDtle : ‖Dt‖ ≤ B := by dsimp [B]; linarith [norm_nonneg F, norm_nonneg U]
  have hDFle : ‖F‖ ≤ B := by dsimp [B]; linarith [norm_nonneg Dt, norm_nonneg U]
  have hDUle (i) : ‖DU i‖ ≤ B := by
    have hh : ‖DU i‖ ≤ ∑ j, ‖DU j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    dsimp [B]
    linarith [norm_nonneg F, norm_nonneg U, norm_nonneg Dt]
  have hHle (i j) : ‖Hess i j‖ ≤ B := by
    have hi : (∑ j, ‖Hess i j‖) ≤ ∑ l, ∑ j, ‖Hess l j‖ :=
      Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun j _ => norm_nonneg _)
        (Finset.mem_univ i)
    have hj : ‖Hess i j‖ ≤ ∑ l, ‖Hess i l‖ :=
      Finset.single_le_sum (fun l _ => norm_nonneg _) (Finset.mem_univ j)
    dsimp [B]
    linarith [norm_nonneg F, norm_nonneg U, norm_nonneg Dt]
  have hs : (∑ i, ∑ j, (ca i j * ‖Hess i j‖ + cb i j * ‖DU i‖)) ≤
      (∑ i, ∑ j, (ca i j + cb i j)) * B := by
    simp_rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have ha := mul_le_mul_of_nonneg_left (hHle i j) (hca i j)
    have hb := mul_le_mul_of_nonneg_left (hDUle i) (hcb i j)
    nlinarith only [ha, hb]
  have hr := mul_le_mul_of_nonneg_left hDtle hcr
  have ht := mul_le_mul_of_nonneg_left hUle hct
  change ‖S‖ ≤ (1 + (∑ i, ∑ j, (ca i j + cb i j)) + cr + ct) * B
  nlinarith only [hn, hs, hr, ht, hDFle]

omit [FiniteDimensional ℝ E] in
private lemma differentiated_chart_packet
    {ν : Measure ℝ} [IsLocallyFiniteMeasure ν] {O : Set Eucl} (hO : IsOpen O)
    {J : Set ℝ} (hJ : IsOpen J) {ρ : ℝ × Eucl → ℝ}
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ (J ×ˢ O))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) (J ×ˢ O))
    (hDA : ∀ i j k, MemLp (fun p => fderiv ℝ (A i j) p
      (0, EuclideanSpace.single k 1)) ∞ (ν.prod (volume.restrict O)))
    (hDDA : ∀ i j k, MemLp (fun p => fderiv ℝ
      (fun q => fderiv ℝ (A i j) q (0, EuclideanSpace.single k 1)) p
        (0, EuclideanSpace.single j 1)) ∞ (ν.prod (volume.restrict O)))
    (hDρ : ∀ k, MemLp (fun p => fderiv ℝ ρ p (0, EuclideanSpace.single k 1))
      ∞ (ν.prod (volume.restrict O)))
    (hTDρ : ∀ k, MemLp (fun p => fderiv ℝ
      (fun q => fderiv ℝ ρ q (0, EuclideanSpace.single k 1)) p (1, 0))
        ∞ (ν.prod (volume.restrict O))) :
    let μ := ν.prod (volume.restrict O)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U Dt F : Lp ℝ 2 μ)
      (DU DF : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ)
      (Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
      (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
        (fun y => DU i (t, y)) (fun y => U (t, y)) O) →
      (∀ i j, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv j
        (fun y => Hess i j (t, y)) (fun y => DU i (t, y)) O) →
      (∀ k, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv k
        (fun y => DF k (t, y)) (fun y => F (t, y)) O) →
      (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ J ×ˢ O →
        (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ) = -∫ p, Dt p * φ p ∂μ) →
      (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ J ×ˢ O →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂μ) =
          (∑ i, ∑ j, ∫ p, A i j p * DU i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) - ∫ p, F p * φ p ∂μ) →
      ∀ k, ∃ S : Lp ℝ 2 μ,
        ‖S‖ ≤ C * (‖DF k‖ + ‖U‖ + ‖Dt‖ + ∑ i, ‖DU i‖ + ∑ i, ∑ j, ‖Hess i j‖) ∧
        (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
          (fun y => Hess i k (t, y)) (fun y => DU k (t, y)) O) ∧
        ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ J ×ˢ O →
          (∫ p, ρ p * DU k p * fderiv ℝ φ p (1, 0) ∂μ) =
            (∑ i, ∑ j, ∫ p, A i j p * Hess i k p *
              fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) - ∫ p, S p * φ p ∂μ := by
  classical
  intro μ
  let ca := fun i j k => (eLpNorm (fun p => fderiv ℝ (A i j) p
    (0, EuclideanSpace.single k 1)) ∞ μ).toReal
  let cb := fun i j k => (eLpNorm (fun p => fderiv ℝ
    (fun q => fderiv ℝ (A i j) q (0, EuclideanSpace.single k 1)) p
      (0, EuclideanSpace.single j 1)) ∞ μ).toReal
  let cr := fun k => (eLpNorm (fun p => fderiv ℝ ρ p (0, EuclideanSpace.single k 1))
    ∞ μ).toReal
  let ct := fun k => (eLpNorm (fun p => fderiv ℝ
    (fun q => fderiv ℝ ρ q (0, EuclideanSpace.single k 1)) p (1, 0)) ∞ μ).toReal
  let ck := fun k => (∑ i, ∑ j, (ca i j k + cb i j k)) + cr k + ct k
  let C := 1 + ∑ k, ck k
  have hck (k) : 0 ≤ ck k := by positivity
  refine ⟨C, by positivity, ?_⟩
  intro U Dt F DU DF Hess hU hHess hDF htime hbase k
  have hIBP (u v : Lp ℝ 2 μ) (i : Fin (Module.finrank ℝ E))
      (hv : ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
        (fun y => v (t, y)) (fun y => u (t, y)) O)
      (φ : ℝ × Eucl → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ J ×ˢ O) :
      (∫ p, u p * fderiv ℝ φ p (0, EuclideanSpace.single i 1) ∂μ) =
        -∫ p, v p * φ p ∂μ :=
    integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
      ((Lp.memLp u).locallyIntegrable (by norm_num))
      ((Lp.memLp v).locallyIntegrable (by norm_num)) i hv φ hφ hφc
      (hφs.trans (prod_mono (subset_univ _) Subset.rfl))
  have hbase' (φ : ℝ × Eucl → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ J ×ˢ O) :
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂μ) =
        (∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
          ∫ p, A ij.1 ij.2 p * DU ij.1 p *
            fderiv ℝ φ p (0, EuclideanSpace.single ij.2 1) ∂μ) - ∫ p, F p * φ p ∂μ := by
    simpa only [Fintype.sum_prod_type] using hbase φ hφ hφc hφs
  obtain ⟨S, _hS, hn, heq⟩ := differentiated_divergence_source (hJ.prod hO)
    (0, EuclideanSpace.single k 1) (1, 0)
    (fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
      (0, EuclideanSpace.single ij.2 1))
    (Lp.memLp U) ((Lp.memLp (DU k)).locallyIntegrable (by norm_num))
    (Lp.memLp Dt) (Lp.memLp (DF k))
    (fun ij => Lp.memLp (DU ij.1))
    (fun ij => (Lp.memLp (Hess ij.1 k)).locallyIntegrable (by norm_num))
    (fun ij => Lp.memLp (Hess ij.1 ij.2))
    (hρ.of_le (by simp)) (fun ij => (hA ij.1 ij.2).of_le (by simp))
    (fun ij => hDA ij.1 ij.2 k) (fun ij => hDDA ij.1 ij.2 k) (hDρ k) (hTDρ k)
    (hIBP U (DU k) k (hU k)) htime
    (fun ij => hIBP (DU ij.1) (Hess ij.1 k) k (hHess ij.1 k))
    (fun ij => hIBP (DU ij.1) (Hess ij.1 ij.2) ij.2 (hHess ij.1 ij.2))
    (hIBP F (DF k) k (hDF k)) hbase'
  simp only [Lp.toLp_coeFn, Fintype.sum_prod_type] at hn
  refine ⟨S, ?_, ?_, ?_⟩
  · have hn' := commutator_norm_majorant (fun i j => ca i j k) (fun i j => cb i j k)
      (cr k) (ct k) (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg S (DF k) U Dt DU Hess hn
    have hkle : ck k ≤ ∑ l, ck l := Finset.single_le_sum (fun l _ => hck l)
      (Finset.mem_univ k)
    apply hn'.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp only [C, ck] at *
    linarith only [hkle]
  · intro i
    filter_upwards [hU k, hU i, hHess i k] with t hk hi hh
    exact hk.comm hi hh
  · intro φ hφ hφc hφs
    simpa only [Fintype.sum_prod_type] using heq φ (hφ.of_le (by simp)) hφc hφs
omit [FiniteDimensional ℝ E] in
private lemma weighted_source_derivatives
    {ν : Measure ℝ} {O : Set Eucl} (hO : IsOpen O)
    (a : Bool → ℝ × Eucl → ℝ)
    (ha : ∀ l, MemLp (a l) ∞ (ν.prod (volume.restrict O)))
    (hDa : ∀ l k, MemLp (fun p => fderiv ℝ (fun y => a l (p.1, y)) p.2
      (EuclideanSpace.single k 1)) ∞ (ν.prod (volume.restrict O)))
    (has : ∀ l, ∀ᵐ t ∂ν, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => a l (t, y)) O) :
    let μ := ν.prod (volume.restrict O)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Bool → Lp ℝ 2 μ)
      (DY : Bool → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
      (∀ l k, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv k
        (fun y => DY l k (t, y)) (fun y => Y l (t, y)) O) →
      ∃ F : Lp ℝ 2 μ, ∃ DF : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ,
        (F =ᵐ[μ] fun p => a false p * Y false p + a true p * Y true p) ∧
        (∀ k, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv k
          (fun y => DF k (t, y)) (fun y => F (t, y)) O) ∧
        ∀ k, ‖DF k‖ ≤ C * (‖Y false‖ + ‖Y true‖ +
          ∑ i, ‖DY false i‖ + ∑ i, ‖DY true i‖) := by
  classical
  intro μ
  let c := fun l => lpNorm (a l) ∞ μ
  let d := fun l k => lpNorm (fun p => fderiv ℝ (fun y => a l (p.1, y)) p.2
    (EuclideanSpace.single k 1)) ∞ μ
  let C := c false + c true + ∑ k, (d false k + d true k)
  have hc (l) : 0 ≤ c l := lpNorm_nonneg
  have hd (l k) : 0 ≤ d l k := lpNorm_nonneg
  refine ⟨C, add_nonneg (add_nonneg (hc false) (hc true))
    (Finset.sum_nonneg fun k _ => add_nonneg (hd false k) (hd true k)), ?_⟩
  intro Y DY hDY
  let F := scalarLpMultiplier (ha false) (Y false) + scalarLpMultiplier (ha true) (Y true)
  have hF : F =ᵐ[μ] fun p => a false p * Y false p + a true p * Y true p := by
    filter_upwards [Lp.coeFn_add (scalarLpMultiplier (ha false) (Y false))
      (scalarLpMultiplier (ha true) (Y true)), scalarLpMultiplier_coeFn (ha false) (Y false),
      scalarLpMultiplier_coeFn (ha true) (Y true)] with p hp hf ht
    exact hp.trans (congrArg₂ (· + ·) hf ht)
  have hsum : F =ᵐ[μ] fun p => ∑ l, a l p * Y l p := by
    simpa only [Fintype.sum_bool, add_comm] using hF
  obtain ⟨DF, hDF, _hformula, hn, _⟩ :=
    exists_lp_spatial_weak_partials_of_ae_eq_finite_sum hO F Y DY a ha hDa has hDY hsum
  refine ⟨F, DF, hF, hDF, ?_⟩
  intro k
  let B := ‖Y false‖ + ‖Y true‖ + ∑ i, ‖DY false i‖ + ∑ i, ‖DY true i‖
  have hB : 0 ≤ B := by positivity
  have hsum0 (l) : 0 ≤ ∑ i, ‖DY l i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hYle (l) : ‖Y l‖ ≤ B := by
    cases l <;> dsimp only [B] <;>
      linarith [norm_nonneg (Y false), norm_nonneg (Y true), hsum0 false, hsum0 true]
  have hDle (l) : ‖DY l k‖ ≤ B := by
    have hs : ‖DY l k‖ ≤ ∑ i, ‖DY l i‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ k)
    cases l <;> dsimp only [B] <;>
      linarith [norm_nonneg (Y false), norm_nonneg (Y true), hsum0 false, hsum0 true]
  have hf := mul_le_mul_of_nonneg_left (hDle false) (hc false)
  have ht := mul_le_mul_of_nonneg_left (hDle true) (hc true)
  have hdf := mul_le_mul_of_nonneg_left (hYle false) (hd false k)
  have hdt := mul_le_mul_of_nonneg_left (hYle true) (hd true k)
  have hdk : d false k + d true k ≤ ∑ i, (d false i + d true i) :=
    Finset.single_le_sum (fun i _ => add_nonneg (hd false i) (hd true i)) (Finset.mem_univ k)
  have hdB := mul_le_mul_of_nonneg_right hdk hB
  have hn' := hn k
  simp only [Fintype.sum_bool] at hn'
  change ‖DF k‖ ≤ C * B
  change ‖DF k‖ ≤ c true * ‖DY true k‖ + d true k * ‖Y true‖ +
    (c false * ‖DY false k‖ + d false k * ‖Y false‖) at hn'
  dsimp only [C]
  nlinarith only [hn', hf, ht, hdf, hdt, hdB]
private lemma finite_data_square_bound {ι : Type*} [Fintype ι] :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (x y z : ℝ) (v : ι → ℝ) (w : ι → ι → ℝ),
      (x + y + z + ∑ i, v i + ∑ i, ∑ j, w i j) ^ 2 ≤
        N * (x ^ 2 + y ^ 2 + z ^ 2 + ∑ i, v i ^ 2 + ∑ i, ∑ j, w i j ^ 2) := by
  classical
  let Idx := Option (Option (Option (ι ⊕ (ι × ι))))
  refine ⟨Fintype.card Idx, by positivity, ?_⟩
  intro x y z v w
  let f : Idx → ℝ
    | none => x
    | some none => y
    | some (some none) => z
    | some (some (some (.inl i))) => v i
    | some (some (some (.inr (i,j)))) => w i j
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Idx => (1 : ℝ)) f
  simpa only [Idx, one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, f,
    add_assoc, add_comm, add_left_comm] using hh

private lemma third_norm_from_second {ι X Y : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {Cs Ch : ℝ} (hCh : 0 ≤ Ch)
    (U Dt : X) (DU DF : ι → X) (Hess : ι → ι → X)
    (S : ι → X) (Third : ι → ι → ι → Y)
    (hS : ∀ k, ‖S k‖ ≤ Cs *
      (‖DF k‖ + ‖U‖ + ‖Dt‖ + ∑ i, ‖DU i‖ + ∑ i, ∑ j, ‖Hess i j‖))
    (hThird : ∀ k, (∑ i, ∑ j, ‖Third i k j‖ ^ 2) ≤
      Ch * (‖S k‖ ^ 2 + ‖DU k‖ ^ 2 + ∑ i, ‖Hess i k‖ ^ 2))
    {Csum : ℝ} (hCsum : 0 ≤ Csum)
    (hsum : ∀ (x y z : ℝ) (v : ι → ℝ) (w : ι → ι → ℝ),
      (x + y + z + ∑ i, v i + ∑ i, ∑ j, w i j) ^ 2 ≤
        Csum * (x ^ 2 + y ^ 2 + z ^ 2 + ∑ i, v i ^ 2 + ∑ i, ∑ j, w i j ^ 2)) :
    (∑ i, ∑ j, ∑ k, ‖Third i j k‖ ^ 2) ≤
      Ch * (Cs ^ 2 * Csum * (Fintype.card ι + 1) + 1) *
        (‖U‖ ^ 2 + ‖Dt‖ ^ 2 + ∑ i, ‖DU i‖ ^ 2 +
          ∑ i, ∑ j, ‖Hess i j‖ ^ 2 + ∑ k, ‖DF k‖ ^ 2) := by
  classical
  let B := ‖U‖ ^ 2 + ‖Dt‖ ^ 2 + ∑ i, ‖DU i‖ ^ 2 + ∑ i, ∑ j, ‖Hess i j‖ ^ 2
  let D := ∑ k, ‖DF k‖ ^ 2
  have hB : 0 ≤ B := by positivity
  have hD : 0 ≤ D := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hSn (k) : ‖S k‖ ^ 2 ≤ Cs ^ 2 * Csum * (‖DF k‖ ^ 2 + B) := by
    have hn := pow_le_pow_left₀ (norm_nonneg (S k)) (hS k) 2
    have hs := mul_le_mul_of_nonneg_left
      (hsum ‖DF k‖ ‖U‖ ‖Dt‖ (fun i => ‖DU i‖) (fun i j => ‖Hess i j‖)) (sq_nonneg Cs)
    dsimp only [B]
    nlinarith only [hn, hs]
  have hSnSum : (∑ k, ‖S k‖ ^ 2) ≤
      Cs ^ 2 * Csum * (D + Fintype.card ι * B) := by
    have hh := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hSn k)
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hh
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D] using hh
  have hSall : (∑ k, ‖S k‖ ^ 2) ≤
      Cs ^ 2 * Csum * (Fintype.card ι + 1) * (B + D) := by
    have hh : D + Fintype.card ι * B ≤ (Fintype.card ι + 1 : ℝ) * (B + D) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ Fintype.card ι by positivity) hD]
    have ht := mul_le_mul_of_nonneg_left hh (mul_nonneg (sq_nonneg Cs) hCsum)
    nlinarith only [hSnSum, ht]
  have hall := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hThird k)
  have hTsum : (∑ k, ∑ i, ∑ j, ‖Third i k j‖ ^ 2) = ∑ i, ∑ k, ∑ j, ‖Third i k j‖ ^ 2 :=
    Finset.sum_comm
  have hHsum : (∑ k, ∑ i, ‖Hess i k‖ ^ 2) = ∑ i, ∑ k, ‖Hess i k‖ ^ 2 :=
    Finset.sum_comm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hTsum, hHsum] at hall
  have htail : (∑ i, ‖DU i‖ ^ 2) + (∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤ B + D := by
    dsimp only [B]
    linarith [sq_nonneg ‖U‖, sq_nonneg ‖Dt‖]
  have hh := mul_le_mul_of_nonneg_left (add_le_add hSall htail) hCh
  change _ ≤ _ * (B + D)
  nlinarith only [hall, hh]
private lemma weighted_equation_of_normalized_time
    {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [Fintype ι]
    {μ : Measure Z} [IsLocallyFiniteMeasure μ] {Ω : Set Z} (hΩ : IsOpen Ω)
    {ρ : Z → ℝ} (A : ι → Z → ℝ) (w : Z) (e : ι → Z)
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ Ω)
    (hA : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (A i) Ω)
    (hρne : ∀ᵐ p ∂μ, ρ p ≠ 0)
    (U Dt Hsrc F : Lp ℝ 2 μ) (V H : ι → Lp ℝ 2 μ)
    (hDt : Dt =ᵐ[μ] fun p => (ρ p)⁻¹ *
      (∑ i, (A i p * H i p + fderiv ℝ (A i) p (e i) * V i p)) + Hsrc p)
    (hF : F =ᵐ[μ] fun p => ρ p * Hsrc p + fderiv ℝ ρ p w * U p)
    (htime : ∀ φ : Z → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∫ p, U p * fderiv ℝ φ p w ∂μ) = -∫ p, Dt p * φ p ∂μ)
    (hspace : ∀ i (φ : Z → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∫ p, V i p * fderiv ℝ φ p (e i) ∂μ) =
        -∫ p, H i p * φ p ∂μ) :
    ∀ φ : Z → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ p, ρ p * U p * fderiv ℝ φ p w ∂μ) =
        (∑ i, ∫ p, A i p * V i p * fderiv ℝ φ p (e i) ∂μ) - ∫ p, F p * φ p ∂μ := by
  classical
  intro φ hφ hφc hφs
  let T := fun i p => (A i p * H i p + fderiv ℝ (A i) p (e i) * V i p) * φ p
  have hT (i) : Integrable (T i) μ := by
    have h₁ := integrable_local_coefficient_test hΩ
      ((Lp.memLp (H i)).locallyIntegrable (by norm_num)) (hA i).continuousOn
      hφ.continuous hφc hφs
    have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ (A i) p (e i)) Ω :=
      ((hA i).fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
    have h₂ := integrable_local_coefficient_test hΩ
      ((Lp.memLp (V i)).locallyIntegrable (by norm_num)) hd.continuousOn
      hφ.continuous hφc hφs
    convert h₁.add h₂ using 1
    ext p
    simp only [T, add_mul, Pi.add_apply]
  have hFI : Integrable (fun p => F p * φ p) μ :=
    ((Lp.memLp F).locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
      hφ.continuous hφc
  have htw := integral_weak_product_deriv hΩ w
    ((Lp.memLp U).locallyIntegrable (by norm_num))
    ((Lp.memLp Dt).locallyIntegrable (by norm_num)) hρ htime hφ hφc hφs
  have hflux (i) := integral_weak_product_deriv hΩ (e i)
    ((Lp.memLp (V i)).locallyIntegrable (by norm_num))
    ((Lp.memLp (H i)).locallyIntegrable (by norm_num)) (hA i) (hspace i) hφ hφc hφs
  have hpoint : (fun p => (ρ p * Dt p + fderiv ℝ ρ p w * U p) * φ p) =ᵐ[μ]
      fun p => (∑ i, T i p) + F p * φ p := by
    filter_upwards [hDt, hF, hρne] with p ht hf hn
    rw [ht, hf]
    simp only [T, ← Finset.sum_mul]
    field_simp
    ring
  have hsum := integral_finsetSum Finset.univ (fun i _ => hT i)
  have hsumI : Integrable (fun p => ∑ i, T i p) μ := integrable_finsetSum _ (fun i _ => hT i)
  rw [integral_congr_ae hpoint, integral_add hsumI hFI, hsum] at htw
  have hfluxsum : (∑ i, ∫ p, A i p * V i p * fderiv ℝ φ p (e i) ∂μ) =
      -(∑ i, ∫ p, T i p ∂μ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hflux i
  rw [hfluxsum]
  linarith only [htw]
private def smallerLp {Y : Type*} [MeasurableSpace Y] {μ ν : Measure Y}
    (h : ν ≤ μ) (f : Lp ℝ 2 μ) : Lp ℝ 2 ν :=
  ((Lp.memLp f).mono_measure h).toLp f

private lemma smallerLp_coeFn {Y : Type*} [MeasurableSpace Y] {μ ν : Measure Y}
    (h : ν ≤ μ) (f : Lp ℝ 2 μ) : smallerLp h f =ᵐ[ν] f :=
  ((Lp.memLp f).mono_measure h).coeFn_toLp

private lemma smallerLp_norm {Y : Type*} [MeasurableSpace Y] {μ ν : Measure Y}
    (h : ν ≤ μ) (f : Lp ℝ 2 μ) : ‖smallerLp h f‖ ≤ ‖f‖ := by
  rw [smallerLp, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ h)

omit [FiniteDimensional ℝ E] in
private lemma smaller_weak_partial {μ ν : Measure ℝ} (ht : ν ≤ μ)
    {O O₀ : Set Eucl} (hO₀ : IsOpen O₀) (hsub : O₀ ⊆ O)
    (u v : Lp ℝ 2 (μ.prod (volume.restrict O))) (i : Fin (Module.finrank ℝ E))
    (hw : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun y => v (t, y)) (fun y => u (t, y)) O) :
    let h := Measure.prod_mono ht (Measure.restrict_mono hsub le_rfl)
    ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
      (fun y => smallerLp h v (t, y)) (fun y => smallerLp h u (t, y)) O₀ := by
  intro h
  filter_upwards [ae_mono ht hw, Measure.ae_ae_of_ae_prod (smallerLp_coeFn h u),
    Measure.ae_ae_of_ae_prod (smallerLp_coeFn h v)] with t hw hu hv
  exact (DeGiorgi.HasWeakPartialDeriv.restrict hO₀ hsub hw).congr_ae
    (EventuallyEq.symm hu) (EventuallyEq.symm hv)

omit [FiniteDimensional ℝ E] in
private lemma normalized_coefficients_smooth
    {Ω : Set (ℝ × Eucl)} (hΩ : IsOpen Ω) {ρ : ℝ × Eucl → ℝ}
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hne : ∀ p ∈ Ω, ρ p ≠ 0)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) Ω) :
    (∀ i j, ContDiffOn ℝ ∞ (fun p => (ρ p)⁻¹ * A i j p) Ω) ∧
      ∀ i, ContDiffOn ℝ ∞ (fun p => (ρ p)⁻¹ *
        ∑ j, fderiv ℝ (fun y => A i j (p.1, y)) p.2 (EuclideanSpace.single j 1)) Ω := by
  refine ⟨fun i j => (hρ.inv hne).mul (hA i j), ?_⟩
  intro i
  apply (hρ.inv hne).mul
  apply ContDiffOn.sum
  intro j _
  apply (coefficient_direction_smooth hΩ (hA i j) (0, EuclideanSpace.single j 1)).congr
  intro p hp
  exact fderiv_spatial_eq_joint hΩ (hA i j) hp _

open DifferentialGeometry.Geometry.Connection

private def nativeMetricFamily (D : RealTimeInterval)
    (g : ℝ → SmoothRiemannianMetric I M) : MetricConnectionFamilyOn (I := I) (M := M) D where
  metric := g
  connection t := leviCivitaConnectionOfMetric (g t)
  metricCompatible t := leviCivitaConnectionOfMetric_isMetricCompatible (g t)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma native_chart_coefficients {T : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn T g) (α : M) :
    let Ω := T.regular ×ˢ Chart.chartTargetEuclid (I := I) α
    IsOpen Ω ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2) Ω ∧
      (∀ i j, ContDiffOn ℝ ∞
        (fun p : ℝ × Eucl => weightedInvGramOnEuclid (g p.1) α i j p.2) Ω) ∧
      ∀ p ∈ Ω, densityOnEuclid (g p.1) α p.2 ≠ 0 := by
  intro Ω
  refine ⟨T.regular_isOpen.prod (chartTargetEuclid_isOpen α),
    densityOnEuclid_family_contDiffOn (G := nativeMetricFamily T g) hg Subset.rfl α, ?_, ?_⟩
  · intro i j
    apply weightedInvGramOnEuclid_family_contDiffOn
      (G := nativeMetricFamily T g) hg Subset.rfl α _ i j
    simp only [Chart.chartTargetEuclid, (isOpen_extChartAt_target (I := I) α).interior_eq]
    exact Subset.rfl
  · intro p hp
    exact (densityOnEuclid_pos (g p.1) α hp.2).ne'

omit [SigmaCompactSpace M] in
private lemma native_chart_scalar_bound {T : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn T g)
    {a b : ℝ} (hKT : Icc a b ⊆ T.regular)
    (hpde : ∀ t ∈ Icc a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O : Set Eucl} (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    MemLp (fun p : ℝ × Eucl => Chart.chartPushedRaw I α (metricScalarAt (g p.1)) p.2)
      ∞ ((volume.restrict (Icc a b)).prod (volume.restrict O)) := by
  have ht := (traceTimeDerivMetric_comp_chartInverse_continuousOn
    (G := nativeMetricFamily T g) hg hKT α).mono (prod_mono Subset.rfl hOs)
  have hcont : ContinuousOn (fun p : ℝ × Eucl => Chart.chartPushedRaw I α
      (metricScalarAt (g p.1)) p.2) (Icc a b ×ˢ closure O) := by
    apply (ht.const_mul (-1 / 2)).congr
    intro p hp
    simp only [Chart.chartPushedRaw, hOs hp.2, ↓reduceIte]
    change metricScalarAt (g p.1) _ = (-1 / 2) * traceTimeDerivMetric (I := I) g p.1 _
    rw [PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g (hpde p.1 hp.1)]
    ring
  exact compact_product_coefficient_bound hO hOc hcont
private lemma two_family_square_bound {ι : Type*} [Fintype ι] :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (x y : ℝ) (v w : ι → ℝ),
      (x + y + ∑ i, v i + ∑ i, w i) ^ 2 ≤
        N * (x ^ 2 + y ^ 2 + ∑ i, v i ^ 2 + ∑ i, w i ^ 2) := by
  classical
  let Idx := Option (Option (Bool × ι))
  refine ⟨Fintype.card Idx, by positivity, ?_⟩
  intro x y v w
  let f : Idx → ℝ
    | none => x
    | some none => y
    | some (some (false,i)) => v i
    | some (some (true,i)) => w i
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Idx => (1 : ℝ)) f
  simpa only [Idx, one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, f,
    add_assoc, add_comm, add_left_comm] using hh

private lemma family_norm_square_bound {ι X Y : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (U H : X) (DU DH : ι → X) (DF : ι → Y) {C Csum : ℝ}
    (hDF : ∀ k, ‖DF k‖ ≤ C * (‖H‖ + ‖U‖ + ∑ i, ‖DH i‖ + ∑ i, ‖DU i‖))
    (hsum : (‖H‖ + ‖U‖ + ∑ i, ‖DH i‖ + ∑ i, ‖DU i‖) ^ 2 ≤
      Csum * (‖H‖ ^ 2 + ‖U‖ ^ 2 + ∑ i, ‖DH i‖ ^ 2 + ∑ i, ‖DU i‖ ^ 2)) :
    (∑ k, ‖DF k‖ ^ 2) ≤ (Fintype.card ι * C ^ 2 * Csum) *
      (‖H‖ ^ 2 + ‖U‖ ^ 2 + ∑ i, ‖DH i‖ ^ 2 + ∑ i, ‖DU i‖ ^ 2) := by
  have hn (k) := pow_le_pow_left₀ (norm_nonneg (DF k)) (hDF k) 2
  have hh := mul_le_mul_of_nonneg_left hsum (sq_nonneg C)
  have hnn (k) : ‖DF k‖ ^ 2 ≤ C ^ 2 * Csum *
      (‖H‖ ^ 2 + ‖U‖ ^ 2 + ∑ i, ‖DH i‖ ^ 2 + ∑ i, ‖DU i‖ ^ 2) := by
    nlinarith only [hn k, hh]
  have hall := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hnn k
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hall
private lemma metric_raw_third_derivatives
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {T : RealTimeInterval}
    (hg : MetricFamilySmoothOn T g) {a b c d : ℝ}
    (hab : a < b) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hKT : Icc a b ⊆ T.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc a b, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun z => (g z).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O O₀ : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O) :
    let ν := volume.restrict (Icc a b)
    let μ := ν.prod (volume.restrict O)
    let μ₀ := (volume.restrict (Icc c d)).prod (volume.restrict O₀)
    let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
    let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (U Dt Hsrc : Lp ℝ 2 μ)
      (DU DH : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ)
      (Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
      (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
        (fun y => DU i (t, y)) (fun y => U (t, y)) O) →
      (∀ i j, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv j
        (fun y => Hess i j (t, y)) (fun y => DU i (t, y)) O) →
      (∀ k, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv k
        (fun y => DH k (t, y)) (fun y => Hsrc (t, y)) O) →
      (Dt =ᵐ[μ] fun p => (ρ p)⁻¹ *
        (∑ i, ∑ j, (A i j p * Hess i j p +
          fderiv ℝ (fun y => A i j (p.1, y)) p.2 (EuclideanSpace.single j 1) * DU i p)) +
            Hsrc p) →
      (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ O →
        (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ) = -∫ p, Dt p * φ p ∂μ) →
      ∃ Third : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
        (∑ i, ∑ j, ∑ k, ‖Third i j k‖ ^ 2) ≤ N *
          (‖U‖ ^ 2 + ‖Dt‖ ^ 2 + ‖Hsrc‖ ^ 2 + ∑ i, ‖DU i‖ ^ 2 +
            ∑ i, ∑ j, ‖Hess i j‖ ^ 2 + ∑ k, ‖DH k‖ ^ 2) ∧
        ∀ i j k, ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv k
          (fun y => Third i j k (t, y)) (fun y => Hess i j (t, y)) O₀ := by
  classical
  intro ν μ μ₀ ρ A
  let Ω := T.regular ×ˢ Chart.chartTargetEuclid (I := I) α
  obtain ⟨hΩ, hρ, hA, hρne⟩ := native_chart_coefficients hg α
  have hsub : Icc a b ×ˢ closure O ⊆ Ω := prod_mono hKT hOs
  have hsubOpen : Ioo a b ×ˢ O ⊆ Ω :=
    (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hsub
  have hρjet := compact_coefficient_jets hO.measurableSet hOc hΩ hsub hρ
  have hAjet (i j) := compact_coefficient_jets hO.measurableSet hOc hΩ hsub (hA i j)
  have hρinv : MemLp (fun p : ℝ × Eucl => (ρ p)⁻¹) ∞ μ :=
    compact_product_coefficient_bound hO.measurableSet hOc
      ((hρ.inv hρne).continuousOn.mono hsub)
  have hSc := native_chart_scalar_bound hg hKT hpde α hO.measurableSet hOc hOs
  obtain ⟨r, har, hrb, K, hK, hKO, χ, hχ, hχc, hχΩ, hχK, hχzero, hχone⟩ :=
    spacetime_interior_cutoff hac hcd hdb hO
      (hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)) hO₀O
  obtain ⟨Ch, hCh, hsecond⟩ := localized_chart_hessian g₀ hg hab har hrb hac hcd hdb hKT
    hb hpde α hO hOc hOs hK hKO hO₀ hO₀O hχ hχc hχΩ hχK hχzero hχone
    (hρ.mono hsubOpen) (fun i j => (hA i j).mono hsubOpen)
    hρjet.1 hρinv hSc (fun i j => (hAjet i j).1)
  let acoef : Bool → ℝ × Eucl → ℝ
    | false => ρ
    | true => fun p => fderiv ℝ ρ p (1, 0)
  have hacoef (l) : ContDiffOn ℝ ∞ (acoef l) Ω := by
    cases l
    · exact hρ
    · exact coefficient_direction_smooth hΩ hρ (1, 0)
  have hacoefb (l) : MemLp (acoef l) ∞ μ :=
    (compact_coefficient_jets hO.measurableSet hOc hΩ hsub (hacoef l)).1
  have hdacoef (l) := coefficient_spatial_jet_bounds hO.measurableSet hOc hΩ hsub (hacoef l)
  obtain ⟨Cw, hCw, hforce⟩ := weighted_source_derivatives (ν := ν) hO acoef hacoefb
    (fun l k => (hdacoef l).1 (EuclideanSpace.single k 1))
    (fun l => (hdacoef l).2)
  obtain ⟨Cs, hCs, hdiff⟩ := differentiated_chart_packet (ν := ν) hO isOpen_Ioo A
    (hρ.mono hsubOpen) (fun i j => (hA i j).mono hsubOpen)
    (fun i j k => (hAjet i j).2.1 (0, EuclideanSpace.single k 1))
    (fun i j k => (hAjet i j).2.2 (0, EuclideanSpace.single k 1)
      (0, EuclideanSpace.single j 1))
    (fun k => hρjet.2.1 (0, EuclideanSpace.single k 1))
    (fun k => hρjet.2.2 (0, EuclideanSpace.single k 1) (1, 0))
  obtain ⟨Csum, hCsum, hsum⟩ := finite_data_square_bound (ι := Fin (Module.finrank ℝ E))
  obtain ⟨Ctwo, hCtwo, htwo⟩ := two_family_square_bound (ι := Fin (Module.finrank ℝ E))
  let C₃ := Ch * (Cs ^ 2 * Csum * (Fintype.card (Fin (Module.finrank ℝ E)) + 1) + 1)
  let Cf := Fintype.card (Fin (Module.finrank ℝ E)) * Cw ^ 2 * Ctwo
  have hC₃ : 0 ≤ C₃ := by positivity
  have hCf : 0 ≤ Cf := by positivity
  refine ⟨C₃ * (1 + Cf), by positivity, ?_⟩
  intro U Dt Hsrc DU DH Hess hU hHess hDH hDt htime
  let Y : Bool → Lp ℝ 2 μ | false => Hsrc | true => U
  let DY : Bool → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ | false => DH | true => DU
  have hDY (l k) : ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv k
      (fun y => DY l k (t, y)) (fun y => Y l (t, y)) O := by
    cases l
    · exact hDH k
    · exact hU k
  obtain ⟨F, DF, hF, hDF, hDFn⟩ := hforce Y DY hDY
  have hmem : ∀ᵐ p ∂μ, p ∈ Ω := by
    apply (Measure.ae_prod_iff_ae_ae hΩ.measurableSet).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    exact hsub ⟨ht, subset_closure hy⟩
  have hDtjoint : Dt =ᵐ[μ] fun p => (ρ p)⁻¹ *
      (∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
        (A ij.1 ij.2 p * Hess ij.1 ij.2 p +
          fderiv ℝ (A ij.1 ij.2) p (0, EuclideanSpace.single ij.2 1) * DU ij.1 p)) +
            Hsrc p := by
    filter_upwards [hDt, hmem] with p ht hp
    rw [ht, Fintype.sum_prod_type]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_spatial_eq_joint hΩ (hA i j) hp]
  have hspace (ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E))
      (φ : ℝ × Eucl → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ O) :
      (∫ p, DU ij.1 p * fderiv ℝ φ p (0, EuclideanSpace.single ij.2 1) ∂μ) =
        -∫ p, Hess ij.1 ij.2 p * φ p ∂μ :=
    integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
      ((Lp.memLp (DU ij.1)).locallyIntegrable (by norm_num))
      ((Lp.memLp (Hess ij.1 ij.2)).locallyIntegrable (by norm_num)) ij.2 (hHess ij.1 ij.2)
      φ hφ hφc (hφs.trans (prod_mono (subset_univ _) Subset.rfl))
  have hbase := weighted_equation_of_normalized_time (isOpen_Ioo.prod hO)
    (fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) => A ij.1 ij.2)
    (1, 0) (fun ij => (0, EuclideanSpace.single ij.2 1))
    ((hρ.mono hsubOpen).of_le (by simp))
    (fun ij => ((hA ij.1 ij.2).mono hsubOpen).of_le (by simp))
    (hmem.mono fun p hp => hρne p hp) U Dt Hsrc F
    (fun ij => DU ij.1) (fun ij => Hess ij.1 ij.2) hDtjoint hF htime hspace
  have hbase' (φ : ℝ × Eucl → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ O) := hbase φ hφ hφc hφs
  simp only [Fintype.sum_prod_type] at hbase'
  choose S hSn hDcomm hSeq using hdiff U Dt F DU DF Hess hU hHess hDF htime hbase'
  choose P hPn hPweak using fun k => hsecond (DU k) (S k) (fun i => Hess i k) (hDcomm k) (hSeq k)
  let Third := fun i j k => P j i k
  refine ⟨Third, ?_, fun i j k => hPweak j i k⟩
  have hthird := third_norm_from_second hCh U Dt DU DF Hess S Third hSn hPn hCsum hsum
  have hDFbound := family_norm_square_bound U Hsrc DU DH DF hDFn
    (htwo ‖Hsrc‖ ‖U‖ (fun i => ‖DH i‖) (fun i => ‖DU i‖))
  let B := ‖U‖ ^ 2 + ‖Dt‖ ^ 2 + ‖Hsrc‖ ^ 2 + ∑ i, ‖DU i‖ ^ 2 +
    ∑ i, ∑ j, ‖Hess i j‖ ^ 2 + ∑ k, ‖DH k‖ ^ 2
  have hH0 : 0 ≤ ∑ i, ∑ j, ‖Hess i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hDH0 : 0 ≤ ∑ k, ‖DH k‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hsourceB : ‖Hsrc‖ ^ 2 + ‖U‖ ^ 2 + (∑ i, ‖DH i‖ ^ 2) + (∑ i, ‖DU i‖ ^ 2) ≤ B := by
    dsimp only [B]
    linarith [sq_nonneg ‖Dt‖]
  have hDFB : (∑ k, ‖DF k‖ ^ 2) ≤ Cf * B :=
    hDFbound.trans (mul_le_mul_of_nonneg_left hsourceB hCf)
  have hinputB : ‖U‖ ^ 2 + ‖Dt‖ ^ 2 + (∑ i, ‖DU i‖ ^ 2) +
      (∑ i, ∑ j, ‖Hess i j‖ ^ 2) + (∑ k, ‖DF k‖ ^ 2) ≤ (1 + Cf) * B := by
    dsimp only [B] at *
    nlinarith only [hDFB, sq_nonneg ‖Hsrc‖, hDH0]
  have hh := mul_le_mul_of_nonneg_left hinputB hC₃
  change _ ≤ C₃ * (1 + Cf) * B
  change _ ≤ C₃ * _ at hthird
  nlinarith only [hthird, hh]

private lemma varying_coefficient_norm_square
    {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] {μ : Measure Z}
    (a : ι → Z → ℝ) (ha : ∀ i, MemLp (a i) ∞ μ) (C : ι → ℝ)
    (hC : ∀ i, ∀ᵐ p ∂μ, ‖a i p‖ ≤ C i)
    (Y : ι → Lp ℝ 2 μ) (F : Lp ℝ 2 μ)
    (hF : F =ᵐ[μ] fun p => ∑ i, a i p * Y i p) :
    ‖F‖ ^ 2 ≤ (∑ i, C i ^ 2) * ∑ i, ‖Y i‖ ^ 2 := by
  have hn := norm_varying_coefficient_sum_le a ha C hC Y F hF
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ C (fun i => ‖Y i‖)
  exact (pow_le_pow_left₀ (norm_nonneg F) hn 2).trans hs

omit [FiniteDimensional ℝ E] in
private lemma mixed_formula_norm_bound
    {μ : Measure ℝ} {O : Set Eucl}
    (B : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (b : Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (hB : ∀ i j, MemLp (B i j) ∞ (μ.prod (volume.restrict O)))
    (hb : ∀ i, MemLp (b i) ∞ (μ.prod (volume.restrict O)))
    (hDB : ∀ i j k, MemLp (fun p => fderiv ℝ (fun y => B i j (p.1, y)) p.2
      (EuclideanSpace.single k 1)) ∞ (μ.prod (volume.restrict O)))
    (hDb : ∀ i k, MemLp (fun p => fderiv ℝ (fun y => b i (p.1, y)) p.2
      (EuclideanSpace.single k 1)) ∞ (μ.prod (volume.restrict O))) :
    let ν := μ.prod (volume.restrict O)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (DU DH Mixed : Fin (Module.finrank ℝ E) → Lp ℝ 2 ν)
      (Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 ν)
      (Third : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Lp ℝ 2 ν),
      (∀ k, Mixed k =ᵐ[ν] fun p =>
        (∑ i, ∑ j, (B i j p * Third i j k p +
          fderiv ℝ (fun y => B i j (p.1, y)) p.2 (EuclideanSpace.single k 1) * Hess i j p)) +
        (∑ i, (b i p * Hess i k p +
          fderiv ℝ (fun y => b i (p.1, y)) p.2 (EuclideanSpace.single k 1) * DU i p)) + DH k p) →
      (∑ k, ‖Mixed k‖ ^ 2) ≤ C * ((∑ i, ‖DU i‖ ^ 2) + (∑ k, ‖DH k‖ ^ 2) +
        (∑ i, ∑ j, ‖Hess i j‖ ^ 2) + ∑ i, ∑ j, ∑ k, ‖Third i j k‖ ^ 2) := by
  classical
  intro ν
  let Idx := Option (((Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) × Bool) ⊕
    (Fin (Module.finrank ℝ E) × Bool))
  let a : Fin (Module.finrank ℝ E) → Idx → ℝ × Eucl → ℝ
    | _, none => fun _ => 1
    | _, some (.inl ((i, j), false)) => B i j
    | k, some (.inl ((i, j), true)) => fun p =>
      fderiv ℝ (fun y => B i j (p.1, y)) p.2 (EuclideanSpace.single k 1)
    | _, some (.inr (i, false)) => b i
    | k, some (.inr (i, true)) => fun p =>
      fderiv ℝ (fun y => b i (p.1, y)) p.2 (EuclideanSpace.single k 1)
  have ha (k l) : MemLp (a k l) ∞ ν := by
    rcases l with _ | (⟨⟨i, j⟩, v⟩ | ⟨i, v⟩)
    · exact memLp_top_const 1
    · cases v
      · exact hB i j
      · exact hDB i j k
    · cases v
      · exact hb i
      · exact hDb i k
  let ca := fun k l => (eLpNorm (a k l) ∞ ν).toReal
  let Ck := fun k => ∑ l, ca k l ^ 2
  refine ⟨2 * ∑ k, Ck k, by positivity, ?_⟩
  intro DU DH Mixed Hess Third hMixed
  let Y : Fin (Module.finrank ℝ E) → Idx → Lp ℝ 2 ν
    | k, none => DH k
    | k, some (.inl ((i, j), false)) => Third i j k
    | _, some (.inl ((i, j), true)) => Hess i j
    | k, some (.inr (i, false)) => Hess i k
    | _, some (.inr (i, true)) => DU i
  have heq (k) : Mixed k =ᵐ[ν] fun p => ∑ l, a k l p * Y k l p := by
    filter_upwards [hMixed k] with p hp
    rw [hp]
    simp only [Idx, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_bool, a, Y, one_mul, Finset.sum_add_distrib]
    ring
  have hn (k) := varying_coefficient_norm_square (a k) (ha k) (ca k)
    (fun l => memLp_top_ae_norm_bound (ha k l)) (Y k) (Mixed k) (heq k)
  let Eall := (∑ i, ‖DU i‖ ^ 2) + (∑ k, ‖DH k‖ ^ 2) +
    (∑ i, ∑ j, ‖Hess i j‖ ^ 2) + ∑ i, ∑ j, ∑ k, ‖Third i j k‖ ^ 2
  have hYn (k) : (∑ l, ‖Y k l‖ ^ 2) ≤ 2 * Eall := by
    have hDH : ‖DH k‖ ^ 2 ≤ ∑ j, ‖DH j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖DH j‖) (Finset.mem_univ k)
    have hH : (∑ i, ‖Hess i k‖ ^ 2) ≤ ∑ i, ∑ j, ‖Hess i j‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.single_le_sum
        (fun j _ => sq_nonneg ‖Hess i j‖) (Finset.mem_univ k)
    have hT : (∑ i, ∑ j, ‖Third i j k‖ ^ 2) ≤ ∑ i, ∑ j, ∑ l, ‖Third i j l‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.single_le_sum (fun l _ => sq_nonneg ‖Third i j l‖) (Finset.mem_univ k)
    have hDU0 : 0 ≤ ∑ i, ‖DU i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hDH0 : 0 ≤ ∑ i, ‖DH i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hT0 : 0 ≤ ∑ i, ∑ j, ∑ l, ‖Third i j l‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun l _ => sq_nonneg _
    simp only [Idx, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_bool, Y, Finset.sum_add_distrib, Eall]
    linarith only [hDH, hH, hT, hDU0, hDH0, hT0]
  have hM (k) : ‖Mixed k‖ ^ 2 ≤ Ck k * (2 * Eall) :=
    (hn k).trans (mul_le_mul_of_nonneg_left (hYn k)
      (Finset.sum_nonneg fun l _ => sq_nonneg _))
  have hh := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hM k
  rw [← Finset.sum_mul] at hh
  change _ ≤ (2 * ∑ k, Ck k) * Eall
  nlinarith only [hh]

private lemma smallerLp_integral {Y : Type*} [MeasurableSpace Y] {μ ν : Measure Y}
    (h : ν ≤ μ) {S : Set Y} (hν : ν = μ.restrict S) (f : Lp ℝ 2 μ)
    {k : Y → ℝ} (hk : support k ⊆ S) :
    (∫ p, smallerLp h f p * k p ∂ν) = ∫ p, f p * k p ∂μ := by
  calc
    _ = ∫ p, f p * k p ∂ν := by
      apply integral_congr_ae
      filter_upwards [smallerLp_coeFn h f] with p hp
      exact congrArg (fun z : ℝ => z * k p) hp
    _ = _ := by
      rw [hν]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp
      rw [notMem_support.mp (fun hm => hp (hk hm)), mul_zero]

omit [FiniteDimensional ℝ E] in
private lemma inner_product_measure {a b c d : ℝ} {O O₀ : Set Eucl}
    (ht : Icc c d ⊆ Icc a b) (hx : O₀ ⊆ O) :
    (volume.restrict (Icc c d)).prod (volume.restrict O₀) =
      ((volume.restrict (Icc a b)).prod (volume.restrict O)).restrict (Icc c d ×ˢ O₀) := by
  rw [← Measure.prod_restrict, Measure.restrict_restrict_of_subset ht,
    Measure.restrict_restrict_of_subset hx]


private lemma normalized_finite_formula {ι : Type*} [Fintype ι]
    (r h : ℝ) (A D J : ι → ι → ℝ) (v : ι → ℝ) :
    r * (∑ i, ∑ j, (A i j * J i j + D i j * v i)) + h =
      (∑ i, ∑ j, (r * A i j) * J i j) +
        (∑ i, (r * ∑ j, D i j) * v i) + h := by
  simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_mul, mul_assoc]

private lemma finite_linear_source_congr {Z ι : Type*} [MeasurableSpace Z] [Fintype ι]
    {μ : Measure Z} (c : ι → Z → ℝ) (q : Z → ℝ)
    {u v : ι → Z → ℝ} {f h R : Z → ℝ}
    (hR : R =ᵐ[μ] fun p => q p + (∑ i, c i p * u i p) + f p)
    (hu : ∀ i, u i =ᵐ[μ] v i) (hf : f =ᵐ[μ] h) :
    R =ᵐ[μ] fun p => q p + (∑ i, c i p * v i p) + h p := by
  filter_upwards [hR, ae_all_iff.mpr hu, hf] with p hr hp hf
  simpa only [hp, hf] using hr

private lemma finite_affine_source_congr {Z ι : Type*} [MeasurableSpace Z] [Fintype ι]
    {μ : Measure Z} (c z : ι → Z → ℝ) (q : Z → ℝ)
    {u v : ι → Z → ℝ} {f h R : Z → ℝ}
    (hR : R =ᵐ[μ] fun p => q p + (∑ i, (z i p + c i p * u i p)) + f p)
    (hu : ∀ i, u i =ᵐ[μ] v i) (hf : f =ᵐ[μ] h) :
    R =ᵐ[μ] fun p => q p + (∑ i, (z i p + c i p * v i p)) + h p := by
  filter_upwards [hR, ae_all_iff.mpr hu, hf] with p hr hp hf
  simpa only [hp, hf] using hr

omit [FiniteDimensional ℝ E] in
private abbrev spatialDerivativeData
    {ν : Measure ℝ} (O : Set Eucl) (S : Set ℝ)
    (B : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (bvec : Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (U Hsrc : ℝ × Eucl → ℝ)
    (DU DH : Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ) (bound : ℝ) : Prop :=
  let μ₀ := ν.prod (volume.restrict O)
  ∃ J : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
        ∃ R : Lp ℝ 2 μ₀,
        ∃ Third : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
          Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
        ∃ Mixed : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
          (‖R‖ ^ 2 + (∑ i, ∑ j, ‖J i j‖ ^ 2) +
            (∑ i, ∑ j, ∑ k, ‖Third i j k‖ ^ 2) + (∑ k, ‖Mixed k‖ ^ 2) ≤
            bound) ∧
          (∀ i j, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv j
            (fun y => J i j (t, y)) (fun y => DU i (t, y)) O) ∧
          (∀ i j k, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv k
            (fun y => Third i j k (t, y)) (fun y => J i j (t, y)) O) ∧
          (∀ᵐ t ∂ν, MemWkp 3 2 (fun y => U (t, y)) O) ∧
          (∀ k, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv k
            (fun y => Mixed k (t, y)) (fun y => R (t, y)) O) ∧
          (R =ᵐ[μ₀] fun p => (∑ i, ∑ j, B i j p * J i j p) +
            (∑ i, bvec i p * DU i p) + Hsrc p) ∧
          (∀ k, Mixed k =ᵐ[μ₀] fun p =>
            (∑ i, ∑ j, (B i j p * Third i j k p +
              fderiv ℝ (fun y => B i j (p.1, y)) p.2 (EuclideanSpace.single k 1) * J i j p)) +
            (∑ i, (bvec i p * J i k p +
              fderiv ℝ (fun y => bvec i (p.1, y)) p.2 (EuclideanSpace.single k 1) * DU i p)) +
            DH k p) ∧
          (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ S ×ˢ O →
            Integrable (fun p => U p * fderiv ℝ φ p (1, 0)) μ₀ ∧
            Integrable (fun p => R p * φ p) μ₀ ∧
            (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ₀) = -∫ p, R p * φ p ∂μ₀) ∧
          ∀ k (φ : ℝ × Eucl → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ S ×ˢ O →
            Integrable (fun p => DU k p * fderiv ℝ φ p (1, 0)) μ₀ ∧
            Integrable (fun p => Mixed k p * φ p) μ₀ ∧
            (∫ p, DU k p * fderiv ℝ φ p (1, 0) ∂μ₀) = -∫ p, Mixed k p * φ p ∂μ₀

omit [FiniteDimensional ℝ E] in
private lemma spatialDerivativeData_congr_mono
    {ν : Measure ℝ} {O : Set Eucl} (hO : IsOpen O) {S : Set ℝ}
    {B : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ}
    {bvec : Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ}
    {U U' H H' : ℝ × Eucl → ℝ}
    {DU DU' DH DH' : Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ} {bound bound' : ℝ}
    (h : spatialDerivativeData (ν := ν) O S B bvec U H DU DH bound)
    (hU : U =ᵐ[ν.prod (volume.restrict O)] U')
    (hH : H =ᵐ[ν.prod (volume.restrict O)] H')
    (hDU : ∀ i, DU i =ᵐ[ν.prod (volume.restrict O)] DU' i)
    (hDH : ∀ i, DH i =ᵐ[ν.prod (volume.restrict O)] DH' i)
    (hbound : bound ≤ bound') :
    spatialDerivativeData (ν := ν) O S B bvec U' H' DU' DH' bound' := by
  obtain ⟨J, R, Third, Mixed, hn, hh, hth, hW, hm, hR, hMeq, htime, hDtime⟩ := h
  refine ⟨J, R, Third, Mixed, hn.trans hbound, ?_, hth, ?_, hm, ?_, ?_, ?_, ?_⟩
  · intro i j
    filter_upwards [hh i j, Measure.ae_ae_of_ae_prod (hDU i)] with t hw he
    exact hw.congr_ae he EventuallyEq.rfl
  · filter_upwards [hW, Measure.ae_ae_of_ae_prod hU] with t hw he
    exact (MemWkp_congr_ae (by norm_num : (1 : ℝ≥0∞) ≤ 2) hO he).mp hw
  · exact finite_linear_source_congr bvec (fun p => ∑ i, ∑ j, B i j p * J i j p)
      hR hDU hH
  · intro k
    exact finite_affine_source_congr
      (fun i p => fderiv ℝ (fun y => bvec i (p.1, y)) p.2 (EuclideanSpace.single k 1))
      (fun i p => bvec i p * J i k p)
      (fun p => ∑ i, ∑ j, (B i j p * Third i j k p +
        fderiv ℝ (fun y => B i j (p.1, y)) p.2 (EuclideanSpace.single k 1) * J i j p))
      (hMeq k) hDU (hDH k)
  · intro φ hφ hφc hφs
    obtain ⟨hI, hJ, hEq⟩ := htime φ hφ hφc hφs
    have he := hU.mono fun p hp => congrArg (fun z => z * fderiv ℝ φ p (1, 0)) hp
    exact ⟨hI.congr he, hJ, (integral_congr_ae he).symm.trans hEq⟩
  · intro k φ hφ hφc hφs
    obtain ⟨hI, hJ, hEq⟩ := hDtime k φ hφ hφc hφs
    have he := (hDU k).mono fun p hp => congrArg (fun z => z * fderiv ℝ φ p (1, 0)) hp
    exact ⟨hI.congr he, hJ, (integral_congr_ae he).symm.trans hEq⟩

private lemma metric_raw_full_derivatives
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {T : RealTimeInterval}
    (hg : MetricFamilySmoothOn T g) {a b c d : ℝ}
    (hab : a < b) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hKT : Icc a b ⊆ T.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc a b, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc a b, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun z => (g z).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O O₀ : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O) :
    let ν := volume.restrict (Icc a b)
    let μ := ν.prod (volume.restrict O)
    let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
    let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
    let B := fun i j p => (ρ p)⁻¹ * A i j p
    let bvec := fun i p => (ρ p)⁻¹ * ∑ j,
      fderiv ℝ (fun y => A i j (p.1, y)) p.2 (EuclideanSpace.single j 1)
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (U Dt Hsrc : Lp ℝ 2 μ)
      (DU DH : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ)
      (Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
      (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
        (fun y => DU i (t, y)) (fun y => U (t, y)) O) →
      (∀ i j, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv j
        (fun y => Hess i j (t, y)) (fun y => DU i (t, y)) O) →
      (∀ k, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv k
        (fun y => DH k (t, y)) (fun y => Hsrc (t, y)) O) →
      (Dt =ᵐ[μ] fun p => (ρ p)⁻¹ *
        (∑ i, ∑ j, (A i j p * Hess i j p +
          fderiv ℝ (fun y => A i j (p.1, y)) p.2 (EuclideanSpace.single j 1) * DU i p)) +
            Hsrc p) →
      (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ O →
        (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ) = -∫ p, Dt p * φ p ∂μ) →
      spatialDerivativeData (ν := volume.restrict (Icc c d)) O₀ (Ioo c d) B bvec U Hsrc
        (fun i => DU i) (fun i => DH i)
        (N * (‖U‖ ^ 2 + ‖Dt‖ ^ 2 + ‖Hsrc‖ ^ 2 + (∑ i, ‖DU i‖ ^ 2) +
          (∑ i, ∑ j, ‖Hess i j‖ ^ 2) + ∑ k, ‖DH k‖ ^ 2)) := by
  classical
  intro ν μ ρ A B bvec
  let μ₀ := (volume.restrict (Icc c d)).prod (volume.restrict O₀)
  obtain ⟨Nt, hNt, hthird⟩ := metric_raw_third_derivatives g₀ hg hab hac hcd hdb hKT
    hb hpde α hO hOc hOs hO₀ hO₀O
  let Ω := T.regular ×ˢ Chart.chartTargetEuclid (I := I) α
  obtain ⟨hΩ, hρ, hA, hρne⟩ := native_chart_coefficients hg α
  have hO₀c := hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)
  have hsub : Icc c d ×ˢ closure O₀ ⊆ Ω :=
    Set.prod_mono ((Icc_subset_Icc hac.le hdb.le).trans hKT)
      (hO₀O.trans (subset_closure.trans hOs))
  obtain ⟨hBs, hbs⟩ := normalized_coefficients_smooth hΩ A hρ hρne hA
  have hBj (i j) := compact_coefficient_jets hO₀.measurableSet hO₀c hΩ hsub (hBs i j)
  have hbj (i) := compact_coefficient_jets hO₀.measurableSet hO₀c hΩ hsub (hbs i)
  have hBD (i j) := coefficient_spatial_jet_bounds hO₀.measurableSet hO₀c hΩ hsub (hBs i j)
  have hbD (i) := coefficient_spatial_jet_bounds hO₀.measurableSet hO₀c hΩ hsub (hbs i)
  obtain ⟨Nm, hNm, hmixed⟩ := mixed_formula_norm_bound B bvec
    (fun i j => (hBj i j).1) (fun i => (hbj i).1)
    (fun i j k => (hBD i j).1 (EuclideanSpace.single k 1))
    (fun i k => (hbD i).1 (EuclideanSpace.single k 1))
  refine ⟨(1 + Nt) * (1 + Nm), by positivity, ?_⟩
  intro U Dt Hsrc DU DH Hess hU hHess hDH hDt htime
  obtain ⟨Third, hThirdn, hThirdw⟩ := hthird U Dt Hsrc DU DH Hess hU hHess hDH hDt htime
  have ht : volume.restrict (Icc c d) ≤ ν :=
    Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl
  have hx : O₀ ⊆ O := subset_closure.trans hO₀O
  have hle : μ₀ ≤ μ := Measure.prod_mono ht (Measure.restrict_mono hx le_rfl)
  have hres : μ₀ = μ.restrict (Icc c d ×ˢ O₀) :=
    inner_product_measure (Icc_subset_Icc hac.le hdb.le) hx
  let U₀ := smallerLp hle U
  let H₀ := smallerLp hle Hsrc
  let R := smallerLp hle Dt
  let V₀ := fun i => smallerLp hle (DU i)
  let DH₀ := fun i => smallerLp hle (DH i)
  let J := fun i j => smallerLp hle (Hess i j)
  have hU₀ := smallerLp_coeFn hle U
  have hH₀ := smallerLp_coeFn hle Hsrc
  have hR := smallerLp_coeFn hle Dt
  have hV₀ (i) := smallerLp_coeFn hle (DU i)
  have hDH₀ (i) := smallerLp_coeFn hle (DH i)
  have hJ (i j) := smallerLp_coeFn hle (Hess i j)
  have hu (i) := smaller_weak_partial ht hO₀ hx U (DU i) i (hU i)
  have hh (i j) := smaller_weak_partial ht hO₀ hx (DU i) (Hess i j) j (hHess i j)
  have hd (i) := smaller_weak_partial ht hO₀ hx Hsrc (DH i) i (hDH i)
  have hthird₀ (i j k) : ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv k
      (fun y => Third i j k (t, y)) (fun y => J i j (t, y)) O₀ := by
    filter_upwards [hThirdw i j k, Measure.ae_ae_of_ae_prod (hJ i j)] with t hw he
    exact hw.congr_ae (EventuallyEq.symm he) EventuallyEq.rfl
  have hReq : R =ᵐ[μ₀] fun p => (∑ i, ∑ j, B i j p * J i j p) +
      (∑ i, bvec i p * V₀ i p) + H₀ p := by
    filter_upwards [hR, hH₀, ae_all_iff.mpr hV₀,
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hJ i)), ae_mono hle hDt]
      with p hr hf hv hj hdt
    rw [hr, hdt, normalized_finite_formula]
    simp only [B, bvec, J, V₀, H₀, hj, hv, hf]
  have htime₀ (φ : ℝ × Eucl → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφs : tsupport φ ⊆ Ioo c d ×ˢ O₀) :
      (∫ p, U₀ p * fderiv ℝ φ p (1, 0) ∂μ₀) = -∫ p, R p * φ p ∂μ₀ := by
    have hφC := hφs.trans (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
    rw [smallerLp_integral hle hres U
      (subset_closure.trans ((tsupport_fderiv_apply_subset ℝ (1, 0)).trans hφC)),
      smallerLp_integral hle hres Dt (subset_closure.trans hφC)]
    exact htime φ hφ hφc
      (hφs.trans (Set.prod_mono (Ioo_subset_Ioo hac.le hdb.le) hx))
  obtain ⟨Mixed, hMixedw, hMixedeq, hW, hDUtime⟩ := exists_mixed_of_spatial_bootstrap hO₀
    U₀ R H₀ V₀ DH₀ J Third B bvec (fun i j => (hBj i j).1) (fun i => (hbj i).1)
    (fun i j k => (hBD i j).1 (EuclideanSpace.single k 1))
    (fun i k => (hbD i).1 (EuclideanSpace.single k 1))
    (fun i j => (hBD i j).2) (fun i => (hbD i).2)
    hu hh hthird₀ hd hReq htime₀
  have hMixedn := hmixed V₀ DH₀ Mixed J Third hMixedeq
  refine ⟨J, R, Third, Mixed, ?_, ?_, hthird₀, ?_, hMixedw, ?_, ?_, ?_, ?_⟩
  · have hRn := pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle Dt) 2
    have hJn : (∑ i, ∑ j, ‖J i j‖ ^ 2) ≤ ∑ i, ∑ j, ‖Hess i j‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle (Hess i j)) 2
    have hVn : (∑ i, ‖V₀ i‖ ^ 2) ≤ ∑ i, ‖DU i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle (DU i)) 2
    have hDn : (∑ i, ‖DH₀ i‖ ^ 2) ≤ ∑ i, ‖DH i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle (DH i)) 2
    have hMn := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hVn hDn) hJn)
      hThirdn) hNm
    have hextra := mul_nonneg hNm (add_nonneg (add_nonneg (sq_nonneg ‖U‖)
      (sq_nonneg ‖Dt‖)) (sq_nonneg ‖Hsrc‖))
    nlinarith only [hRn, hJn, hThirdn, hMixedn, hMn, hextra, sq_nonneg ‖U‖,
      sq_nonneg ‖Hsrc‖, sq_nonneg ‖Dt‖,
      Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖DU i‖),
      Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖DH i‖)]
  · intro i j
    filter_upwards [hh i j, Measure.ae_ae_of_ae_prod (hV₀ i)] with t hw he
    exact hw.congr_ae he EventuallyEq.rfl
  · filter_upwards [hW, Measure.ae_ae_of_ae_prod hU₀] with t hw he
    exact (MemWkp_congr_ae (by norm_num : (1 : ℝ≥0∞) ≤ 2) hO₀ he).mp hw
  · filter_upwards [hReq, hH₀, ae_all_iff.mpr hV₀] with p hr hf hv
    simpa only [H₀, V₀, hf, hv] using hr
  · intro k
    filter_upwards [hMixedeq k, hDH₀ k, ae_all_iff.mpr hV₀] with p hm hd hv
    simpa only [DH₀, V₀, hd, hv] using hm
  · intro φ hφ hφc hφs
    have huI := ((Lp.memLp U).mono_measure hle).locallyIntegrable (by norm_num)
      |>.integrable_smul_right_of_hasCompactSupport
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hφc.fderiv_apply ℝ (1, 0))
    have hrI := (Lp.memLp R).locallyIntegrable (by norm_num)
      |>.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
    refine ⟨huI, hrI, ?_⟩
    have he := integral_congr_ae (hU₀.mono fun p hp =>
      congrArg (fun z => z * fderiv ℝ φ p (1, 0)) hp)
    exact he.symm.trans (htime₀ φ hφ hφc hφs)
  · intro k φ hφ hφc hφs
    obtain ⟨hI, hJ, hEq⟩ := hDUtime k φ hφ hφc hφs
    have he := (hV₀ k).mono fun p hp => congrArg (fun z => z * fderiv ℝ φ p (1, 0)) hp
    exact ⟨hI.congr he, hJ, (integral_congr_ae he).symm.trans hEq⟩

/-- Interior third spatial and mixed time-space weak derivatives for the original native
scalar Ricci-flow trajectory, with geometry-first product-L² bounds. -/
theorem scalarWeakBoundarySpatialBootstrap
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {c d : ℝ} (hlc : lo < c) (hcd : c < d) (hdh : d < hi)
    {O₀ : Set Eucl} (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let μO := (volume : Measure Eucl).restrict O
  let μProd := ν.prod μO
  let ν₀ := (volume.restrict (Icc c d)).prod ((volume : Measure Eucl).restrict O₀)
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
  let R := chartRestrictionLp g₀ α hO.measurableSet hOc hOs 2
  let Q := R.comp (scalarH1ToL2 g₀)
  let ρ := fun t y => densityOnEuclid (I := I) (g t) α y
  let A := fun t i j y => weightedInvGramOnEuclid (I := I) (g t) α i j y
  let B := fun t i j y => (ρ t y)⁻¹ * A t i j y
  let b := fun t i y => (ρ t y)⁻¹ *
    (∑ j, fderiv ℝ (fun z => A t i j z) y (EuclideanSpace.single j 1))
  ∃ N : ℝ, 1 ≤ N ∧
    ∀ (f₀ : L) (F : Lp L 2 ν) (V : Lp X 2 ν),
      (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) =
            -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)) →
      let U : Lp ℝ 2 μProd := (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
        (Q.compLpL 2 ν V)
      let DU : Fin (Module.finrank ℝ E) → Lp ℝ 2 μProd := fun i =>
        (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
          ((scalarChartPartial g₀ α hO hOc hOs i).compLpL 2 ν V)
      let Hsrc : Lp ℝ 2 μProd := (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
        (R.compLpL 2 ν F)
      ∀ DH : Fin (Module.finrank ℝ E) → Lp ℝ 2 μProd,
        (∀ k, ∀ᵐ t ∂ν, _root_.DeGiorgi.HasWeakPartialDeriv k
          (fun y => DH k (t, y)) (fun y => Hsrc (t, y)) O) →
      ∃ Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 ν₀,
        ∃ Dt : Lp ℝ 2 ν₀,
        ∃ Third : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
          Fin (Module.finrank ℝ E) → Lp ℝ 2 ν₀,
        ∃ Mixed : Fin (Module.finrank ℝ E) → Lp ℝ 2 ν₀,
          (‖Dt‖ ^ 2 + (∑ i, ∑ j, ‖Hess i j‖ ^ 2) +
            (∑ i, ∑ j, ∑ k, ‖Third i j k‖ ^ 2) + (∑ k, ‖Mixed k‖ ^ 2) ≤
            N * (‖V‖ ^ 2 + ‖F‖ ^ 2 + ∑ k, ‖DH k‖ ^ 2)) ∧
          (∀ i j, ∀ᵐ t ∂volume.restrict (Icc c d),
            _root_.DeGiorgi.HasWeakPartialDeriv j
              (fun y => Hess i j (t, y)) (fun y => DU i (t, y)) O₀) ∧
          (∀ i j k, ∀ᵐ t ∂volume.restrict (Icc c d),
            _root_.DeGiorgi.HasWeakPartialDeriv k
              (fun y => Third i j k (t, y)) (fun y => Hess i j (t, y)) O₀) ∧
          (∀ᵐ t ∂volume.restrict (Icc c d),
            DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 3 2
              (fun y => U (t, y)) O₀) ∧
          (∀ k, ∀ᵐ t ∂volume.restrict (Icc c d),
            _root_.DeGiorgi.HasWeakPartialDeriv k
              (fun y => Mixed k (t, y)) (fun y => Dt (t, y)) O₀) ∧
          (Dt =ᵐ[ν₀] fun p => (∑ i, ∑ j, B p.1 i j p.2 * Hess i j p) +
            (∑ i, b p.1 i p.2 * DU i p) + Hsrc p) ∧
          (∀ k, Mixed k =ᵐ[ν₀] fun p =>
            (∑ i, ∑ j, (B p.1 i j p.2 * Third i j k p +
              fderiv ℝ (fun y => B p.1 i j y) p.2 (EuclideanSpace.single k 1) *
                Hess i j p)) +
            (∑ i, (b p.1 i p.2 * Hess i k p +
              fderiv ℝ (fun y => b p.1 i y) p.2 (EuclideanSpace.single k 1) * DU i p)) +
            DH k p) ∧
          (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo c d ×ˢ O₀ →
            Integrable (fun p => U p * fderiv ℝ φ p (1, 0)) ν₀ ∧
            Integrable (fun p => Dt p * φ p) ν₀ ∧
            (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν₀) = -∫ p, Dt p * φ p ∂ν₀) ∧
          ∀ k (φ : ℝ × Eucl → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo c d ×ˢ O₀ →
            Integrable (fun p => DU k p * fderiv ℝ φ p (1, 0)) ν₀ ∧
            Integrable (fun p => Mixed k p * φ p) ν₀ ∧
            (∫ p, DU k p * fderiv ℝ φ p (1, 0) ∂ν₀) = -∫ p, Mixed k p * φ p ∂ν₀
 := by
  classical
  intro μ₀ L X K ν μO μProd ν₀ pt μ e R Q ρ A B bvec
  let a := (lo + c) / 2
  let b := (d + hi) / 2
  have hla : lo < a := by dsimp only [a]; linarith only [hlc]
  have hac : a < c := by dsimp only [a]; linarith only [hlc]
  have hdb : d < b := by dsimp only [b]; linarith only [hdh]
  have hbh : b < hi := by dsimp only [b]; linarith only [hdh]
  have hab : a < b := hac.trans (hcd.trans hdb)
  have hO₀c : IsCompact (closure O₀) :=
    hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)
  have hex := exists_open_between_and_isCompact_closure hO₀c hO hO₀O
  let O₁ : Set Eucl := hex.choose
  have hO₁ : IsOpen O₁ := hex.choose_spec.1
  have hO₀₁ : closure O₀ ⊆ O₁ := hex.choose_spec.2.1
  have hO₁O : closure O₁ ⊆ O := hex.choose_spec.2.2.1
  have hO₁c : IsCompact (closure O₁) := hex.choose_spec.2.2.2
  have hO₁s : closure O₁ ⊆ Chart.chartTargetEuclid (I := I) α :=
    hO₁O.trans (subset_closure.trans hOs)
  have htimeSub : Icc a b ⊆ Icc lo hi := Icc_subset_Icc hla.le hbh.le
  have hspaceSub : O₁ ⊆ O := subset_closure.trans hO₁O
  have rawProducer := metric_raw_full_derivatives g₀ hg hab hac hcd hdb
    (htimeSub.trans hKD) (fun t ht => hb t (htimeSub ht))
    (fun t ht => hpde t (htimeSub ht)) α hO₁ hO₁c hO₁s hO₀ hO₀₁
  let Nr := rawProducer.choose
  have hNr := rawProducer.choose_spec.1
  have hraw := rawProducer.choose_spec.2
  have firstProducer := scalarWeakBoundaryInteriorRegularity g₀ hg hlt hKD hb hpde α
    hO hOc hOs hla hab hbh hO₁ hO₁O
  let N₁ := firstProducer.choose
  have hN₁ := firstProducer.choose_spec.1
  have hfirst := firstProducer.choose_spec.2
  have dataProducer :=
    scalarWeakBoundaryChartEquation g₀ hg hlt hKD hb hpde α hO hOc hOs
  let N₀ := dataProducer.2.2.2.choose
  have hN₀ := dataProducer.2.2.2.choose_spec.1
  have hdata := dataProducer.2.2.2.choose_spec.2.2.2.2
  let Ctot := N₀ + N₁ + 1
  have hCtot : 0 ≤ Ctot := by dsimp only [Ctot]; linarith only [hN₀, hN₁]
  refine ⟨1 + Nr * Ctot, le_add_of_nonneg_right (mul_nonneg hNr hCtot), ?_⟩
  intro f₀ F V hw U DU Hsrc DH hDH
  have firstData := hfirst f₀ F V hw
  let Hess₁ := firstData.choose
  let Dt₁ := firstData.choose_spec.choose
  have firstFacts := firstData.choose_spec.choose_spec
  have hfirstNorm := firstFacts.1
  have hHess₁ := firstFacts.2.1
  have hDt₁ := firstFacts.2.2.2.1
  have htime₁ := firstFacts.2.2.2.2
  have dataFacts := hdata f₀ F V hw
  have hdataNorm := dataFacts.1
  have hpart := dataFacts.2.2.2.2.2.1
  let ν₁ := volume.restrict (Icc a b)
  let μ₁ := ν₁.prod (volume.restrict O₁)
  have ht : ν₁ ≤ ν := Measure.restrict_mono htimeSub le_rfl
  have hle : μ₁ ≤ μProd := Measure.prod_mono ht (Measure.restrict_mono hspaceSub le_rfl)
  let U₁ := smallerLp hle U
  let H₁ := smallerLp hle Hsrc
  let DU₁ := fun i => smallerLp hle (DU i)
  let DH₁ := fun i => smallerLp hle (DH i)
  have hU₁ := smallerLp_coeFn hle U
  have hH₁ := smallerLp_coeFn hle Hsrc
  have hDU₁ (i) := smallerLp_coeFn hle (DU i)
  have hDH₁ (i) := smallerLp_coeFn hle (DH i)
  have hpart₁ (i) := smaller_weak_partial ht hO₁ hspaceSub U (DU i) i (hpart.mono fun t ht => ht i)
  have hDHweak (i) := smaller_weak_partial ht hO₁ hspaceSub Hsrc (DH i) i (hDH i)
  have hHweak (i j) : ∀ᵐ t ∂ν₁, DeGiorgi.HasWeakPartialDeriv j
      (fun y => Hess₁ i j (t, y)) (fun y => DU₁ i (t, y)) O₁ := by
    filter_upwards [hHess₁ i j, Measure.ae_ae_of_ae_prod (hDU₁ i)] with t hw he
    exact hw.congr_ae (EventuallyEq.symm he) EventuallyEq.rfl
  have hDteq : Dt₁ =ᵐ[μ₁] fun p => (ρ p.1 p.2)⁻¹ *
      (∑ i, ∑ j, (A p.1 i j p.2 * Hess₁ i j p +
        fderiv ℝ (fun y => A p.1 i j y) p.2 (EuclideanSpace.single j 1) * DU₁ i p)) +
          H₁ p := by
    filter_upwards [hDt₁, hH₁, ae_all_iff.mpr hDU₁] with p hd hh hv
    simpa only [H₁, DU₁, hh, hv] using hd
  have htime₁' (φ : ℝ × Eucl → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφs : tsupport φ ⊆ Ioo a b ×ˢ O₁) :
      (∫ p, U₁ p * fderiv ℝ φ p (1, 0) ∂μ₁) = -∫ p, Dt₁ p * φ p ∂μ₁ := by
    have he := integral_congr_ae (hU₁.mono fun p hp =>
      congrArg (fun z => z * fderiv ℝ φ p (1, 0)) hp)
    exact he.trans (htime₁ φ hφ hφc hφs).2.2
  have rawData := hraw U₁ Dt₁ H₁ DU₁ DH₁ Hess₁ hpart₁ hHweak hDHweak hDteq htime₁'
  have ht₀ : volume.restrict (Icc c d) ≤ ν₁ :=
    Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl
  have hx₀ : O₀ ⊆ O₁ := subset_closure.trans hO₀₁
  have hle₀ : ν₀ ≤ μ₁ := Measure.prod_mono ht₀ (Measure.restrict_mono hx₀ le_rfl)
  have hUeq : U₁ =ᵐ[ν₀] U := ae_mono hle₀ hU₁
  have hHeq : H₁ =ᵐ[ν₀] Hsrc := ae_mono hle₀ hH₁
  have hDUeq (i) : DU₁ i =ᵐ[ν₀] DU i := ae_mono hle₀ (hDU₁ i)
  have hDHeq (i) : DH₁ i =ᵐ[ν₀] DH i := ae_mono hle₀ (hDH₁ i)
  have hUn := pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle U) 2
  have hHn := pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle Hsrc) 2
  have hDUn : (∑ i, ‖DU₁ i‖ ^ 2) ≤ ∑ i, ‖DU i‖ ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle (DU i)) 2
  have hDHn : (∑ i, ‖DH₁ i‖ ^ 2) ≤ ∑ i, ‖DH i‖ ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle (DH i)) 2
  have hDH0 : 0 ≤ ∑ i, ‖DH i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hbound : ‖U₁‖ ^ 2 + ‖Dt₁‖ ^ 2 + ‖H₁‖ ^ 2 + (∑ i, ‖DU₁ i‖ ^ 2) +
      (∑ i, ∑ j, ‖Hess₁ i j‖ ^ 2) + (∑ i, ‖DH₁ i‖ ^ 2) ≤
      Ctot * (‖V‖ ^ 2 + ‖F‖ ^ 2 + ∑ i, ‖DH i‖ ^ 2) := by
    have hm₀ := mul_nonneg (zero_le_one.trans hN₀) hDH0
    have hm₁ := mul_nonneg (zero_le_one.trans hN₁) hDH0
    dsimp only [Ctot]
    nlinarith only [hUn, hHn, hDUn, hDHn, hdataNorm, hfirstNorm, hm₀, hm₁,
      sq_nonneg ‖V‖, sq_nonneg ‖F‖]
  have hbnd := mul_le_mul_of_nonneg_left hbound hNr
  have hfinalBound : Nr * (‖U₁‖ ^ 2 + ‖Dt₁‖ ^ 2 + ‖H₁‖ ^ 2 +
      (∑ i, ‖DU₁ i‖ ^ 2) + (∑ i, ∑ j, ‖Hess₁ i j‖ ^ 2) + ∑ i, ‖DH₁ i‖ ^ 2) ≤
      (1 + Nr * Ctot) * (‖V‖ ^ 2 + ‖F‖ ^ 2 + ∑ i, ‖DH i‖ ^ 2) := by
    nlinarith only [hbnd, sq_nonneg ‖V‖, sq_nonneg ‖F‖, hDH0]
  exact spatialDerivativeData_congr_mono hO₀ rawData hUeq hHeq hDUeq hDHeq hfinalBound

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
