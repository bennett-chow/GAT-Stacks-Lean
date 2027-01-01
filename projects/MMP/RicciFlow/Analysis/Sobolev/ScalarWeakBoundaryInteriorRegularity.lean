/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation
import RicciFlow.Analysis.Sobolev.LocalChartEnergy
import DifferentialGeometry.Analysis.Sobolev.Euclidean.DivergenceForm
import DifferentialGeometry.Analysis.Sobolev.Euclidean.SliceWkp
import DifferentialGeometry.Analysis.Sobolev.Tools.DifferenceQuotientProductWeakLimitLocal
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.NormBounds
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.Integration
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.WeakDerivative
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.FluxBounds
import DifferentialGeometry.Analysis.Sobolev.Nirenberg.TestFunction.SourceBounds
import DifferentialGeometry.Analysis.Sobolev.Tools.DifferenceQuotientBounds
import DifferentialGeometry.Analysis.Sobolev.Tools.RestrictedDiffQuotLp
import DifferentialGeometry.Analysis.Integration.Lp.SpacetimeDual
import DifferentialGeometry.Analysis.Integration.Lp.BilinearForm
import DifferentialGeometry.Analysis.Integration.Lp.Curry
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeWeakDual
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.ForcedTimeH1Energy
import DifferentialGeometry.Analysis.Parabolic.Energy.TimeCutoff
import DifferentialGeometry.Analysis.Parabolic.WeakEquationTensor
import DifferentialGeometry.Analysis.Sobolev.WeakDerivativeWeight

/-!
# Interior regularity of native scalar weak evolutions

Local quantitative Sobolev and difference-quotient constructions on the original
native scalar H¹ carrier. The moving-metric headline is assembled from these
constructions and the actual coordinate weak equation.
-/

noncomputable section

open Bundle Manifold MeasureTheory Filter Function Set
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open scoped InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma chart_memWkp_one (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) :
    MemWkp 1 2
      (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g a) : Eucl → ℝ) O := by
  apply MemWkp.one_iff_memW1p.mpr
  refine ⟨Lp.memLp _, fun i => ⟨scalarChartPartial g α hO hOc hOs i a, Lp.memLp _, ?_⟩⟩
  exact scalarChartPartial_hasWeakPartialDeriv g α hO hOc hOs a i

private lemma chart_sobolev_norm_bound (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : TensorH1Compl g 0 0,
      iteratedWeakSobolevNorm 1 2
        (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g a) : Eucl → ℝ) O ≤
          ENNReal.ofReal (C * ‖a‖) := by
  let Q := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
  let D := scalarChartPartial g α hO hOc hOs
  refine ⟨‖Q‖ + ∑ i, ‖D i‖, add_nonneg (norm_nonneg Q)
    (Finset.sum_nonneg fun i _ => norm_nonneg (D i)), ?_⟩
  intro a
  have hv := chart_memWkp_one g α hO hOc hOs a
  have hD (i : Fin (Module.finrank ℝ E)) :
      chosenWeakPartialOrZero 2 i (Q a : Eucl → ℝ) O =ᵐ[volume.restrict O]
        (D i a : Eucl → ℝ) :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq hO
      (chosenWeakPartialOrZero_isWeakPartial_of_mem hv.memW1p i)
      (scalarChartPartial_hasWeakPartialDeriv g α hO hOc hOs a i)
      ((chosenWeakPartialOrZero_memLp_of_mem hv.memW1p i).locallyIntegrable (by norm_num))
      ((Lp.memLp _).locallyIntegrable (by norm_num))
  have hzero : eLpNorm (Q a) 2 (volume.restrict O) ≤ ENNReal.ofReal (‖Q‖ * ‖a‖) := by
    rw [← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Q.le_opNorm a)
  have hpart (i : Fin (Module.finrank ℝ E)) :
      eLpNorm (chosenWeakPartialOrZero 2 i (Q a) O) 2 (volume.restrict O) ≤
        ENNReal.ofReal (‖D i‖ * ‖a‖) := by
    rw [eLpNorm_congr_ae (hD i), ← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((D i).le_opNorm a)
  change iteratedWeakSobolevNorm 1 2 (Q a) O ≤ _
  rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial 0 2 O (Q a)]
  simp only [wkpNorm_zero]
  calc
    _ ≤ ENNReal.ofReal (‖Q‖ * ‖a‖) + ∑ i, ENNReal.ofReal (‖D i‖ * ‖a‖) :=
      add_le_add hzero (Finset.sum_le_sum fun i _ => hpart i)
    _ = ENNReal.ofReal ((‖Q‖ + ∑ i, ‖D i‖) * ‖a‖) := by
      rw [add_mul, Finset.sum_mul, ENNReal.ofReal_add
        (mul_nonneg (norm_nonneg Q) (norm_nonneg a))
        (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg (D i)) (norm_nonneg a)),
        ENNReal.ofReal_sum_of_nonneg
          (fun i _ => mul_nonneg (norm_nonneg (D i)) (norm_nonneg a))]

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

private lemma native_chart_ext (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (w v : TensorH1Compl g 0 0)
    (he : (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g w) : Eucl → ℝ)
      =ᵐ[volume.restrict O]
        (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g v) : Eucl → ℝ))
    (hw : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) →
        scalarH1ToL2 g w x = 0)
    (hv : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) →
        scalarH1ToL2 g v x = 0) : w = v := by
  let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
  have hR : R (w - v) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact Lp.ext he
  have hz : (scalarH1ToL2 g (w - v) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (fun _ => (0 : ℝ)) := by
    have hp := chart_pullback_eq_of_restriction g α hO hOc hOs (w - v)
      (f := 0) (by simp) (by
        change (R (w - v) : Eucl → ℝ) =ᵐ[volume.restrict O] 0
        rw [hR]
        exact Lp.coeFn_zero ℝ 2 (volume.restrict O)) (by
          rw [map_sub]
          filter_upwards [hw, hv, Lp.coeFn_sub (scalarH1ToL2 g w) (scalarH1ToL2 g v)]
            with x hx hy hs hxW
          rw [hs, Pi.sub_apply, hx hxW, hy hxW, sub_self])
    simpa only [show (0 : Eucl → ℝ) = (fun _ => 0) from rfl, Chart.chartPullback_zero_fun] using hp
  have hzero : scalarH1ToL2 g (w - v) = 0 :=
    Lp.ext (hz.trans (Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)).symm)
  exact sub_eq_zero.mp ((scalarH1ToL2_injective g) (hzero.trans (map_zero _).symm))

open NirenbergTestFunction

private def nativeChartPullback (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {f : Eucl → ℝ} (hf : MemWkp 1 2 f O) (hfs : tsupport f ⊆ O) : TensorH1Compl g 0 0 :=
  ((exists_native_chartPullback g α hO hOc hOs).choose_spec.2 f hf hfs).choose

private lemma nativeChartPullback_spec (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {f : Eucl → ℝ} (hf : MemWkp 1 2 f O) (hfs : tsupport f ⊆ O) :
    let w := nativeChartPullback g α hO hOc hOs hf hfs
    (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g w) : Eucl → ℝ)
        =ᵐ[volume.restrict O] f ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I M g,
        x ∉ ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) →
          scalarH1ToL2 g w x = 0) ∧
      ‖w‖ ≤ (exists_native_chartPullback g α hO hOc hOs).choose *
        (iteratedWeakSobolevNorm 1 2 f O).toReal :=
  ((exists_native_chartPullback g α hO hOc hOs).choose_spec.2 f hf hfs).choose_spec

private def nativeNirenberg (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O) (a : TensorH1Compl g 0 0) :
    TensorH1Compl g 0 0 :=
  nativeChartPullback g α hO hOc hOs
    ((memWkp_nirenbergTestFunction_of_memWkp_local hO (chart_memWkp_one g α hO hOc hOs a)
      hη hηc k h hroom).mono_set (by norm_num) hO (subset_univ _))
    ((nirenbergTestFunction_tsupport_subset_cthickening k h η _).trans hroom)

private lemma nativeNirenberg_spec (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O) (a : TensorH1Compl g 0 0) :
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let w := nativeNirenberg g α hO hOc hOs hη hηc k h hroom a
    (R w : Eucl → ℝ) =ᵐ[volume.restrict O] nirenbergTestFunction k h η (R a) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I M g,
        x ∉ ((chartAt H α).source ∩ (fun x => toEuclidean (extChartAt I α x)) ⁻¹' O) →
          scalarH1ToL2 g w x = 0) ∧
      ‖w‖ ≤ (exists_native_chartPullback g α hO hOc hOs).choose *
        (iteratedWeakSobolevNorm 1 2 (nirenbergTestFunction k h η (R a)) O).toReal :=
  nativeChartPullback_spec g α hO hOc hOs _ _

private lemma nativeNirenberg_add (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O) (a b : TensorH1Compl g 0 0) :
    nativeNirenberg g α hO hOc hOs hη hηc k h hroom (a + b) =
      nativeNirenberg g α hO hOc hOs hη hηc k h hroom a +
        nativeNirenberg g α hO hOc hOs hη hηc k h hroom b := by
  let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
  let L := nativeNirenberg g α hO hOc hOs hη hηc k h hroom
  have hs := nativeNirenberg_spec g α hO hOc hOs hη hηc k h hroom
  apply native_chart_ext g α hO hOc hOs
  · have ht := nirenbergTestFunction_congr_ae_local hO.measurableSet k h η hroom
      (show (R (a + b) : Eucl → ℝ) =ᵐ[volume.restrict O] (R a : Eucl → ℝ) + R b by
        rw [map_add]; exact Lp.coeFn_add _ _)
    change (R (L (a + b)) : Eucl → ℝ) =ᵐ[volume.restrict O] (R (L a + L b) : Eucl → ℝ)
    rw [map_add]
    filter_upwards [(hs (a + b)).1, (hs a).1, (hs b).1,
      Lp.coeFn_add (R (L a)) (R (L b)), ae_restrict_of_ae ht] with x hx ha hb hadd ht
    rw [hx, ht, nirenbergTestFunction_add, hadd]
    simp only [Pi.add_apply]
    rw [ha, hb]
  · exact (hs (a + b)).2.1
  · rw [map_add]
    filter_upwards [(hs a).2.1, (hs b).2.1,
      Lp.coeFn_add (scalarH1ToL2 g (L a)) (scalarH1ToL2 g (L b))] with x ha hb hadd hx
    rw [hadd, Pi.add_apply, ha hx, hb hx, add_zero]

private lemma nativeNirenberg_smul (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O) (c : ℝ) (a : TensorH1Compl g 0 0) :
    nativeNirenberg g α hO hOc hOs hη hηc k h hroom (c • a) =
      c • nativeNirenberg g α hO hOc hOs hη hηc k h hroom a := by
  let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
  let L := nativeNirenberg g α hO hOc hOs hη hηc k h hroom
  have hs := nativeNirenberg_spec g α hO hOc hOs hη hηc k h hroom
  apply native_chart_ext g α hO hOc hOs
  · have ht := nirenbergTestFunction_congr_ae_local hO.measurableSet k h η hroom
      (show (R (c • a) : Eucl → ℝ) =ᵐ[volume.restrict O] c • (R a : Eucl → ℝ) by
        rw [map_smul]; exact Lp.coeFn_smul _ _)
    change (R (L (c • a)) : Eucl → ℝ) =ᵐ[volume.restrict O] (R (c • L a) : Eucl → ℝ)
    rw [map_smul]
    filter_upwards [(hs (c • a)).1, (hs a).1,
      Lp.coeFn_smul c (R (L a)), ae_restrict_of_ae ht] with x hx ha hmul ht
    rw [hx, ht, nirenbergTestFunction_smul, hmul]
    simp only [Pi.smul_apply]
    rw [ha]
  · exact (hs (c • a)).2.1
  · rw [map_smul]
    filter_upwards [(hs a).2.1, Lp.coeFn_smul c (scalarH1ToL2 g (L a))] with x ha hmul hx
    rw [hmul, Pi.smul_apply, ha hx, smul_zero]

private lemma nativeNirenberg_norm_bound (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {r : ℝ} (hroom : Metric.cthickening r (tsupport η) ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin (Module.finrank ℝ E)) (h : ℝ) (hh : |h| ≤ r)
      (a : TensorH1Compl g 0 0),
      ‖nativeNirenberg g α hO hOc hOs hη hηc k h
        ((Metric.cthickening_mono hh _).trans hroom) a‖ ≤ C * |h⁻¹| ^ 2 * ‖a‖ := by
  let A := (exists_native_chartPullback g α hO hOc hOs).choose
  have hA : 0 ≤ A := (exists_native_chartPullback g α hO hOc hOs).choose_spec.1
  obtain ⟨B, hB, hBb⟩ := chart_sobolev_norm_bound g α hO hOc hOs
  obtain ⟨D, hD, hDb⟩ := exists_wkpNorm_nirenbergTestFunction_le_local hO hη hηc hroom
  refine ⟨A * D * B, by positivity, ?_⟩
  intro k h hh a
  let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
  let f := nirenbergTestFunction k h η (R a)
  have hv := chart_memWkp_one g α hO hOc hOs a
  have hroom' := (Metric.cthickening_mono hh (tsupport η)).trans hroom
  have hn : iteratedWeakSobolevNorm 1 2 f O ≤ ENNReal.ofReal (D * |h⁻¹| ^ 2 * (B * ‖a‖)) := by
    calc
      _ ≤ iteratedWeakSobolevNorm 1 2 f univ :=
        wkpNorm_mono_set (by norm_num) hO (subset_univ _)
          (memWkp_nirenbergTestFunction_of_memWkp_local hO hv hη hηc k h hroom')
      _ ≤ ENNReal.ofReal (D * |h⁻¹| ^ 2) * iteratedWeakSobolevNorm 1 2 (R a) O := hDb k h hh hv
      _ ≤ ENNReal.ofReal (D * |h⁻¹| ^ 2) * ENNReal.ofReal (B * ‖a‖) :=
        mul_le_mul' le_rfl (hBb a)
      _ = _ := (ENNReal.ofReal_mul (mul_nonneg hD (sq_nonneg _))).symm
  have hr := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hD (sq_nonneg _))
    (mul_nonneg hB (norm_nonneg a))) hn
  exact (nativeNirenberg_spec g α hO hOc hOs hη hηc k h hroom' a).2.2.trans
    ((mul_le_mul_of_nonneg_left hr hA).trans_eq (by ring))

private def nativeNirenbergCLM (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O) :
    TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl g 0 0 :=
  LinearMap.mkContinuous
    { toFun := nativeNirenberg g α hO hOc hOs hη hηc k h hroom
      map_add' := nativeNirenberg_add g α hO hOc hOs hη hηc k h hroom
      map_smul' := nativeNirenberg_smul g α hO hOc hOs hη hηc k h hroom }
    ((nativeNirenberg_norm_bound g α hO hOc hOs hη hηc hroom).choose * |h⁻¹| ^ 2)
    (fun a => (nativeNirenberg_norm_bound g α hO hOc hOs hη hηc hroom).choose_spec.2
      k h le_rfl a)

private lemma nativeNirenberg_coeFn (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O) (a : TensorH1Compl g 0 0) :
    (scalarH1ToL2 g (nativeNirenbergCLM g α hO hOc hOs hη hηc k h hroom a) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g]
      Chart.chartPullback I α (nirenbergTestFunction k h η
        (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g a))) :=
  chart_pullback_eq_of_restriction g α hO hOc hOs _
    ((nirenbergTestFunction_tsupport_subset_cthickening k h η _).trans hroom)
    (nativeNirenberg_spec g α hO hOc hOs hη hηc k h hroom a).1
    (nativeNirenberg_spec g α hO hOc hOs hη hηc k h hroom a).2.1

private lemma nativeNirenberg_mass (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O) (a b : TensorH1Compl g 0 0) :
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let L := nativeNirenbergCLM g α hO hOc hOs hη hηc k h hroom
    ⟪R a, R (L b)⟫_ℝ = -∫ x, diffQuot k h (R a) x *
      (η x ^ 2 * diffQuot k h (R b) x) := by
  dsimp only
  rw [L2.inner_def]
  calc
    _ = ∫ x in O,
        (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g a)) x *
          nirenbergTestFunction k h η
            (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g b)) x := by
      apply integral_congr_ae
      filter_upwards [(nativeNirenberg_spec g α hO hOc hOs hη hηc k h hroom b).1]
        with x hx
      simp only [Real.inner_apply]
      exact congrArg (fun y : ℝ =>
        (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g a)) x * y) hx
    _ = _ := integral_mul_nirenbergTestFunction_eq_local hO.measurableSet
      (Lp.memLp _) (Lp.memLp _) hη.continuous hηc k h hroom

private lemma nativeNirenberg_symmetric_nonneg (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O) :
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let L := nativeNirenbergCLM g α hO hOc hOs hη hηc k h hroom
    (∀ a b, -⟪R a, R (L b)⟫_ℝ = -⟪R b, R (L a)⟫_ℝ) ∧
      ∀ a, 0 ≤ -⟪R a, R (L a)⟫_ℝ := by
  dsimp only
  constructor
  · intro a b
    rw [nativeNirenberg_mass, nativeNirenberg_mass]
    congr 2
    apply integral_congr_ae
    filter_upwards with x
    ring
  · intro a
    rw [nativeNirenberg_mass, neg_neg]
    apply integral_nonneg
    intro x
    convert sq_nonneg (η x * diffQuot k h
      (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (scalarH1ToL2 g a)) x) using 1
    dsimp
    ring

private lemma nativeNirenberg_mass_bound (g : SmoothRiemannianMetric I M) (α : M)
    {O O' O'' : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hO' : IsOpen O') (hO'' : IsOpen O'') (hO'c : IsCompact (closure O'))
    (hO'O : closure O' ⊆ O) (hO''c : IsCompact (closure O''))
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ O'') {A : ℝ} (hA : 0 ≤ A) (hηb : ∀ x, |η x| ≤ A)
    {r : ℝ} (hr : 0 < r) (hroom : Metric.cthickening r (closure O'') ⊆ O') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin (Module.finrank ℝ E)) (h : ℝ) (_hh : |h| ≤ r)
      (hs : Metric.cthickening |h| (tsupport η) ⊆ O) (a : TensorH1Compl g 0 0),
      let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g);
      -⟪R a, R (nativeNirenbergCLM g α hO hOc hOs hη hηc k h hs a)⟫_ℝ ≤
        C * ‖a‖ ^ 2 := by
  classical
  let D := scalarChartPartial g α hO hOc hOs
  refine ⟨A ^ 2 * ∑ k, ‖D k‖ ^ 2, by positivity, ?_⟩
  intro k h hh hs a R
  rw [nativeNirenberg_mass, neg_neg]
  have hi := integral_cutoff_sq_diffQuot_le_eLpNorm_weakPartial_sq
    hO hO' hO'' hO'c hO'O hO''c (Lp.memLp (R a)) (Lp.memLp (D k a))
    hη.continuous hηc hηs hA hηb k
    (scalarChartPartial_hasWeakPartialDeriv g α hO hOc hOs a k) hr hroom hh
  have hnorm : (eLpNorm (D k a) 2 (volume.restrict O')).toReal ≤ ‖D k‖ * ‖a‖ := by
    calc
      _ ≤ (eLpNorm (D k a) 2 (volume.restrict O)).toReal :=
        ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
          (eLpNorm_mono_measure _ (Measure.restrict_mono (subset_closure.trans hO'O) le_rfl))
      _ = ‖D k a‖ := (Lp.norm_def _).symm
      _ ≤ _ := (D k).le_opNorm a
  have hsum : ‖D k‖ ^ 2 ≤ ∑ j, ‖D j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖D j‖) (Finset.mem_univ k)
  calc
    _ = ∫ x, η x ^ 2 * (diffQuot k h (R a) x) ^ 2 := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ ≤ _ := hi
    _ ≤ A ^ 2 * (‖D k‖ * ‖a‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq₀ ENNReal.toReal_nonneg
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr hnorm) (sq_nonneg A)
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (sq_nonneg A))
        (sq_nonneg ‖a‖)

private lemma exists_chart_dual {X Y J Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Fintype J] {μ : Measure Z} {ν : Measure Y} [SFinite ν]
    (R : X →L[ℝ] Lp ℝ 2 ν) (D : J → X →L[ℝ] Lp ℝ 2 ν)
    (B : Lp ℝ 2 (μ.prod ν)) (Q : J → Lp ℝ 2 (μ.prod ν)) :
    ∃ ℓ : Lp (X →L[ℝ] ℝ) 2 μ,
      (∀ τ : Lp ℝ 2 μ, ∀ a : X,
        (∫ t, τ t * ℓ t a ∂μ) = (∫ p, τ p.1 * B p * R a p.2 ∂μ.prod ν) -
          ∑ j, ∫ p, τ p.1 * Q j p * D j a p.2 ∂μ.prod ν) ∧
      ∀ v : Lp (X) 2 μ,
        (∫ t, ℓ t (v t) ∂μ) =
          (∫ p, B p * (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
            (R.compLpL 2 μ v)) p ∂μ.prod ν) -
          ∑ j, ∫ p, Q j p * (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
            ((D j).compLpL 2 μ v)) p ∂μ.prod ν := by
  classical
  obtain ⟨L0, hL0, hL0v⟩ := Lp.exists_lp_scalar_dual_integral_uncurry
    (A := Z) (B := Y) (V := X)
    (μ := μ) (ν := ν) R B
  choose L hL hLv using fun j => Lp.exists_lp_scalar_dual_integral_uncurry
    (A := Z) (B := Y) (V := X)
    (μ := μ) (ν := ν) (D j) (Q j)
  refine ⟨L0 - ∑ j, L j, ?_, ?_⟩
  · intro τ a
    have hi (f : Lp (X →L[ℝ] ℝ) 2 μ) :
        Integrable (fun t => τ t * f t a) μ :=
      (Lp.memLp τ).integrable_mul ((ContinuousLinearMap.apply ℝ ℝ a).comp_memLp f)
    calc
      _ = (∫ t, τ t * L0 t a ∂μ) - ∑ j, ∫ t, τ t * L j t a ∂μ := by
        rw [← integral_finsetSum _ (fun j _ => hi (L j)),
          ← integral_sub (hi L0) (integrable_finsetSum _ (fun j _ => hi (L j)))]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub L0 (∑ j, L j), Lp.coeFn_finsetSum Finset.univ L]
          with t ht hs
        rw [ht, Pi.sub_apply, hs]
        simp only [sub_apply, Finset.sum_apply, sum_apply, mul_sub, Finset.mul_sum]
      _ = _ := by rw [hL0]; simp only [hL]
  · intro v
    have hi (f : Lp (X →L[ℝ] ℝ) 2 μ) :
        Integrable (fun t => f t (v t)) μ :=
      memLp_one_iff_integrable.mp
        ((ContinuousLinearMap.apply ℝ ℝ : X →L[ℝ] (X →L[ℝ] ℝ) →L[ℝ] ℝ).memLp_of_bilin
          (p := 2) (q := 2) (μ := μ) 1 (Lp.memLp v) (Lp.memLp f))
    calc
      _ = (∫ t, L0 t (v t) ∂μ) - ∑ j, ∫ t, L j t (v t) ∂μ := by
        rw [← integral_finsetSum _ (fun j _ => hi (L j)),
          ← integral_sub (hi L0) (integrable_finsetSum _ (fun j _ => hi (L j)))]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub L0 (∑ j, L j), Lp.coeFn_finsetSum Finset.univ L]
          with t ht hs
        rw [ht, Pi.sub_apply, hs]
        simp only [sub_apply, Finset.sum_apply, sum_apply]
      _ = _ := by rw [hL0v]; simp only [hLv]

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

private def weightedChartMass {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace Y] {ν : Measure Y} (R : X →L[ℝ] Lp ℝ 2 ν)
    {χ : Y → ℝ} (hχ : MemLp χ ∞ ν) : X →L[ℝ] X →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp R ((scalarLpMultiplier hχ).comp R)

private lemma weightedChartMass_apply {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace Y] {ν : Measure Y}
    (R : X →L[ℝ] Lp ℝ 2 ν) {χ : Y → ℝ} (hχ : MemLp χ ∞ ν) (a b : X) :
    weightedChartMass R hχ a b = ∫ x, χ x * R a x * R b x ∂ν := by
  change ⟪R a, scalarLpMultiplier hχ (R b)⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [scalarLpMultiplier_coeFn hχ (R b)] with x hx
  simp only [Real.inner_apply, hx]
  ring

private lemma weightedChartMass_tensor {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Z} {ν : Measure Y} [SFinite ν]
    (R : X →L[ℝ] Lp ℝ 2 ν) {χ : Y → ℝ} (hχ : MemLp χ ∞ ν)
    (v : Lp X 2 μ) (τ : Lp ℝ 2 μ) (a : X) :
    let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 μ v)
    (∫ t, τ t * weightedChartMass R hχ (v t) a ∂μ) =
      ∫ p, τ p.1 * (χ p.2 * U p) * R a p.2 ∂μ.prod ν := by
  intro U
  calc
    _ = ∫ t, τ t * ⟪(R.compLpL 2 μ v) t, scalarLpMultiplier hχ (R a)⟫_ℝ ∂μ := by
      apply integral_congr_ae
      filter_upwards [R.coeFn_compLpL v] with t ht
      rw [ht]
      rfl
    _ = ∫ p, τ p.1 * ⟪U p, scalarLpMultiplier hχ (R a) p.2⟫_ℝ ∂μ.prod ν :=
      Lp.integral_inner_eq_integral_uncurry_mul _ τ _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae
        (scalarLpMultiplier_coeFn hχ (R a))] with p hp
      simp only [Real.inner_apply, hp]
      ring

private lemma weightedChartMass_nirenberg (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η χ : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hχ : MemLp χ ∞ (volume.restrict O))
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O)
    (hχone : EqOn χ (fun _ => 1) (Metric.cthickening |h| (tsupport η)))
    (a b : TensorH1Compl g 0 0) :
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let L := nativeNirenbergCLM g α hO hOc hOs hη hηc k h hroom
    weightedChartMass R hχ a (L b) = ⟪R a, R (L b)⟫_ℝ := by
  intro R L
  rw [weightedChartMass_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(nativeNirenberg_spec g α hO hOc hOs hη hηc k h hroom b).1] with x hx
  have hx' : (R (L b) : Eucl → ℝ) x = nirenbergTestFunction k h η (R b) x := hx
  simp only [Real.inner_apply, hx']
  by_cases he : x ∈ Metric.cthickening |h| (tsupport η)
  · rw [hχone he]
    ring
  · have hz : nirenbergTestFunction k h η (R b) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hs => he
        (nirenbergTestFunction_tsupport_subset_cthickening k h η (R b) hs)
    simp only [hz, mul_zero]

private lemma native_core_chart_data (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (s : SmoothCcTensorH1 g 0 0) :
    let ψ := Chart.chartPushedRaw I α (TensorRSField.scalar0 s.toCcTensor.toSection)
    let a := smoothToTensorH1Compl g 0 0 s
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    ContDiffOn ℝ ∞ ψ (Chart.chartTargetEuclid (I := I) α) ∧
      (R a : Eucl → ℝ) =ᵐ[volume.restrict O] ψ ∧
      ∀ j, (scalarChartPartial g α hO hOc hOs j a : Eucl → ℝ) =ᵐ[volume.restrict O]
        fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1) := by
  intro ψ a R
  have hc := (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE_contDiffOn α
    (TensorRSField.scalar0_smooth s.toCcTensor.toSection)).comp
    (toEuclidean (E := E)).symm.contDiff.contDiffOn
    (show MapsTo (toEuclidean (E := E)).symm
      (Chart.chartTargetEuclid (I := I) α) (extChartAt I α).target from by
        rintro y ⟨z, hz, rfl⟩
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz)
  have hψ : ContDiffOn ℝ ∞ ψ (Chart.chartTargetEuclid (I := I) α) := by
    refine (hc.of_le (by simp)).congr ?_
    intro y hy
    exact Chart.chartPushedRaw_apply_of_mem α _ hy
  obtain ⟨_, _, _, _, _, _, hq, _, _⟩ :=
    exists_scalarChartPartial_bounds g α O hO hOc hOs
  refine ⟨hψ, (hq s).2.2.1, fun j => ?_⟩
  change (scalarChartPartial g α hO hOc hOs j (smoothToTensorH1Compl g 0 0 s) : Eucl → ℝ)
    =ᵐ[volume.restrict O] _
  rw [scalarChartPartial_apply_core]
  exact scalarChartPartialCore_coeFn g α hO hOc hOs j s

private lemma exists_chart_dual_raw {X Y J Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Fintype J] {μ : Measure Z} {ν : Measure Y} [SFinite ν]
    (R : X →L[ℝ] Lp ℝ 2 ν) (D : J → X →L[ℝ] Lp ℝ 2 ν)
    {B : Z × Y → ℝ} {Q : J → Z × Y → ℝ}
    (hB : MemLp B 2 (μ.prod ν)) (hQ : ∀ j, MemLp (Q j) 2 (μ.prod ν)) :
    ∃ ℓ : Lp (X →L[ℝ] ℝ) 2 μ,
      (∀ τ : Lp ℝ 2 μ, ∀ a : X,
        (∫ t, τ t * ℓ t a ∂μ) = (∫ p, τ p.1 * B p * R a p.2 ∂μ.prod ν) -
          ∑ j, ∫ p, τ p.1 * Q j p * D j a p.2 ∂μ.prod ν) ∧
      ∀ v : Lp X 2 μ,
        (∫ t, ℓ t (v t) ∂μ) =
          (∫ p, B p * (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
            (R.compLpL 2 μ v)) p ∂μ.prod ν) -
          ∑ j, ∫ p, Q j p * (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
            ((D j).compLpL 2 μ v)) p ∂μ.prod ν := by
  classical
  obtain ⟨ℓ, ht, hv⟩ := exists_chart_dual R D (hB.toLp B) (fun j => (hQ j).toLp (Q j))
  refine ⟨ℓ, ?_, ?_⟩
  · intro τ a
    rw [ht]
    apply congrArg₂ (fun x y : ℝ => x - y)
    · apply integral_congr_ae
      filter_upwards [hB.coeFn_toLp] with p hp
      rw [hp]
    · apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      filter_upwards [(hQ j).coeFn_toLp] with p hp
      rw [hp]
  · intro v
    rw [hv]
    apply congrArg₂ (fun x y : ℝ => x - y)
    · apply integral_congr_ae
      filter_upwards [hB.coeFn_toLp] with p hp
      rw [hp]
    · apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      filter_upwards [(hQ j).coeFn_toLp] with p hp
      rw [hp]

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

omit [FiniteDimensional ℝ E] in
private lemma normalized_cutoff_source_memLp
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {a b : ℝ} {S : Set (ℝ × Eucl)} (hS : IsOpen S)
    (hSsub : Icc a b ×ˢ closure O ⊆ S)
    {r : ℝ × Eucl → ℝ} (hr : ContDiffOn ℝ ∞ r S) (hrne : ∀ p ∈ S, r p ≠ 0)
    (U F : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (P : Fin (Module.finrank ℝ E) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O))) :
    let ν := (volume.restrict (Icc a b)).prod (volume.restrict O)
    let C := fun p => (r p)⁻¹ * F p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) * U p
    let Q := fun j p => (η p.2 / r p) * P j p
    let B := fun p => η p.2 * C p - ∑ j, P j p *
      fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)
    MemLp C 2 ν ∧ (∀ j, MemLp (Q j) 2 ν) ∧ MemLp B 2 ν ∧
      ∀ j, MemLp (fun p => P j p *
        fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)) 2 ν := by
  classical
  intro ν C Q B
  let μ := volume.restrict (Icc a b)
  have hηmem : MemLp η ∞ (volume.restrict O) :=
    hη.continuous.memLp_top_of_hasCompactSupport hηc _
  have hlift (f : ℝ × Eucl → ℝ) (hf : ContinuousOn f S) : MemLp f ∞ ν := by
    have he := (hf.mono hSsub).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hOc) (measurableSet_Icc.prod hO.measurableSet)
      (Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at he
    exact he
  have hηp : MemLp (fun p : ℝ × Eucl => η p.2) ∞ ν := hηmem.comp_snd μ
  have hηS : ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => η p.2) S :=
    (hη.comp contDiff_snd).contDiffOn
  have hrinv : MemLp (fun p => (r p)⁻¹) ∞ ν := hlift _ (hr.inv hrne).continuousOn
  have hrt : MemLp (fun p => fderiv ℝ r p (1, 0)) ∞ ν :=
    hlift _ (((hr.fderiv_of_isOpen hS (m := ∞) (by simp)).clm_apply
      contDiffOn_const).continuousOn)
  have hηr : MemLp (fun p => η p.2 / r p) ∞ ν :=
    hlift _ (hηS.div hr hrne).continuousOn
  have hdηr (j : Fin (Module.finrank ℝ E)) :
      MemLp (fun p => fderiv ℝ (fun z : ℝ × Eucl => η z.2 / r z) p
        (0, EuclideanSpace.single j 1)) ∞ ν :=
    hlift _ ((((hηS.div hr hrne).fderiv_of_isOpen hS (m := ∞)
      (by simp)).clm_apply contDiffOn_const).continuousOn)
  have hC : MemLp C 2 ν :=
    (hrinv.fun_mul (r := 2) (Lp.memLp F)).sub
      ((hrinv.fun_mul (r := ∞) hrt).fun_mul (r := 2) (Lp.memLp U))
  have hQ (j) : MemLp (Q j) 2 ν := hηr.fun_mul (r := 2) (Lp.memLp (P j))
  have hB : MemLp B 2 ν := by
    apply (hηp.fun_mul (r := 2) hC).sub
    exact memLp_finsetSum Finset.univ fun j _ =>
      (Lp.memLp (P j)).fun_mul (r := 2) (hdηr j)
  exact ⟨hC, hQ, hB, fun j => (Lp.memLp (P j)).fun_mul (r := 2) (hdηr j)⟩

private lemma native_cutoff_tensor_test (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ O) {a b : ℝ}
    {S : Set (ℝ × Eucl)} (hS : IsOpen S) (hSsub : Icc a b ×ˢ closure O ⊆ S)
    {r : ℝ × Eucl → ℝ} (hr : ContDiffOn ℝ ∞ r S) (hrne : ∀ p ∈ S, r p ≠ 0)
    (U : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (P : Fin (Module.finrank ℝ E) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    {C : ℝ × Eucl → ℝ}
    (hC : MemLp C 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hQ : ∀ j, MemLp (fun p => (η p.2 / r p) * P j p) 2
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (herr : ∀ j, MemLp (fun p => P j p *
      fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)) 2
        ((volume.restrict (Icc a b)).prod (volume.restrict O))) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict O)
    let Q := fun j p => (η p.2 / r p) * P j p
    let B := fun p => η p.2 * C p - ∑ j, P j p *
      fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)
    (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ O →
      (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν) =
        (∑ j, ∫ p, P j p * fderiv ℝ (fun z => φ z / r z) p
          (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, C p * φ p ∂ν) →
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let D := scalarChartPartial g α hO hOc hOs
    ∀ (s : SmoothCcTensorH1 g 0 0) (τ : ℝ → ℝ),
      ContDiff ℝ ∞ τ → HasCompactSupport τ → tsupport τ ⊆ Ioo a b →
      (∫ p, deriv τ p.1 * (η p.2 * U p) *
        R (smoothToTensorH1Compl g 0 0 s) p.2 ∂ν) =
        (∑ j, ∫ p, τ p.1 * Q j p * D j (smoothToTensorH1Compl g 0 0 s) p.2 ∂ν) -
          ∫ p, τ p.1 * B p * R (smoothToTensorH1Compl g 0 0 s) p.2 ∂ν := by
  classical
  intro μ ν Q B hfixed R D s τ hτ hτc hτs
  let : IsFiniteMeasure (volume.restrict O) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hOc.measure_lt_top
  have hηp : MemLp (fun p : ℝ × Eucl => η p.2) ∞ ν :=
    (hη.continuous.memLp_top_of_hasCompactSupport hηc (volume.restrict O)).comp_snd μ
  let ψ := Chart.chartPushedRaw I α (TensorRSField.scalar0 s.toCcTensor.toSection)
  have hs := native_core_chart_data g α hO hOc hOs s
  have hψ : ContDiffOn ℝ ∞ ψ O := hs.1.mono (subset_closure.trans hOs)
  have hψmem : MemLp ψ ∞ (volume.restrict O) :=
    (hs.1.continuousOn.mono hOs).memLp_top_of_subset_isCompact
      hOc hO.measurableSet subset_closure
  have hdψmem (j : Fin (Module.finrank ℝ E)) :
      MemLp (fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1)) ∞ (volume.restrict O) := by
    have hc : ContinuousOn (fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1))
        (closure O) := (((hs.1.fderiv_of_isOpen (Chart.chartTargetEuclid_isOpen (I := I) α)
      (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn).mono hOs
    exact hc.memLp_top_of_subset_isCompact hOc hO.measurableSet subset_closure
  have hτmem : MemLp τ ∞ μ := hτ.continuous.memLp_top_of_hasCompactSupport hτc _
  have hint (A : ℝ × Eucl → ℝ) (hA : MemLp A 2 ν)
      (χ : Eucl → ℝ) (hχ : MemLp χ ∞ (volume.restrict O)) :
      Integrable (fun p => τ p.1 * A p * χ p.2) ν :=
    (((hτmem.comp_fst (volume.restrict O)).fun_mul (r := 2) hA).fun_mul
      (r := 2) (hχ.comp_snd μ)).integrable (by norm_num)
  have hmem : ∀ᵐ p ∂ν, p.1 ∈ Icc a b ∧ p.2 ∈ O := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod hO.measurableSet)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    exact ⟨ht, hx⟩
  have hgood : ∀ᵐ p ∂ν,
      DifferentiableAt ℝ ψ p.2 ∧ DifferentiableAt ℝ r p ∧ r p ≠ 0 := by
    filter_upwards [hmem] with p hp
    have hpS := hSsub ⟨hp.1, subset_closure hp.2⟩
    exact ⟨(hψ.contDiffAt (hO.mem_nhds hp.2)).differentiableAt (by simp),
      (hr.contDiffAt (hS.mem_nhds hpS)).differentiableAt (by simp), hrne p hpS⟩
  have hraw := integral_fixed_density_tensor_test (fun j => EuclideanSpace.single j 1)
    hO hη hηc hηs hψ hgood hfixed hτ hτc hτs
    (fun j => hint (Q j) (hQ j) _ (hdψmem j))
    (fun j => hint _ (herr j) ψ hψmem)
    (hint _ (hηp.fun_mul (r := 2) hC) ψ hψmem)
  have hR := (Measure.quasiMeasurePreserving_snd (μ := μ)
    (ν := volume.restrict O)).ae hs.2.1
  have hD (j) := (Measure.quasiMeasurePreserving_snd (μ := μ)
    (ν := volume.restrict O)).ae (hs.2.2 j)
  calc
    _ = ∫ p, deriv τ p.1 * (η p.2 * U p) * ψ p.2 ∂ν := by
      apply integral_congr_ae
      filter_upwards [hR] with p hp
      exact congrArg (fun y : ℝ => deriv τ p.1 * (η p.2 * U p) * y) hp
    _ = _ := hraw
    _ = _ := by
      apply congrArg₂ (fun x y : ℝ => x - y)
      · apply Finset.sum_congr rfl
        intro j _
        apply integral_congr_ae
        filter_upwards [hD j] with p hp
        exact congrArg (fun y : ℝ => τ p.1 * Q j p * y) hp.symm
      · apply integral_congr_ae
        filter_upwards [hR] with p hp
        exact congrArg (fun y : ℝ => τ p.1 * B p * y) hp.symm

private lemma exists_native_cutoff_mass_dual (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ O) {a b : ℝ} (hab : a < b)
    {S : Set (ℝ × Eucl)} (hS : IsOpen S) (hSsub : Icc a b ×ˢ closure O ⊆ S)
    {r : ℝ × Eucl → ℝ} (hr : ContDiffOn ℝ ∞ r S) (hrne : ∀ p ∈ S, r p ≠ 0)
    (v : Lp (TensorH1Compl g 0 0) 2 (volume.restrict (Icc a b)))
    (U : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hU : U = Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (((chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp
        (scalarH1ToL2 g)).compLpL 2 (volume.restrict (Icc a b)) v))
    (F : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (P : Fin (Module.finrank ℝ E) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O))) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict O)
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let D := scalarChartPartial g α hO hOc hOs
    (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ O →
      (∫ p, r p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
        (∑ j, ∫ p, P j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ p, F p * φ p ∂ν) →
    let C := fun p => (r p)⁻¹ * F p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) * U p
    let Q := fun j p => (η p.2 / r p) * P j p
    let B := fun p => η p.2 * C p - ∑ j, P j p *
      fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)
    let hηmem := hη.continuous.memLp_top_of_hasCompactSupport hηc (volume.restrict O)
    (∀ j, MemLp (Q j) 2 ν) ∧ MemLp B 2 ν ∧
      ∃ ℓ : Lp (TensorH1Compl g 0 0 →L[ℝ] ℝ) 2 μ,
        ∃ w : timeH1 (TensorH1Compl g 0 0 →L[ℝ] ℝ) (b - a),
          (w.toFun =ᵐ[timeMeasure (b - a)] fun t => weightedChartMass R hηmem (v (a + t))) ∧
          (w.deriv =ᵐ[timeMeasure (b - a)] fun t => ℓ (a + t)) ∧
          ∀ z : Lp (TensorH1Compl g 0 0) 2 μ,
            (∫ t, ℓ t (z t) ∂μ) =
              (∫ p, B p * (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
                (R.compLpL 2 μ z)) p ∂ν) -
              ∑ j, ∫ p, Q j p * (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
                ((D j).compLpL 2 μ z)) p ∂ν := by
  classical
  intro μ ν R D hweak C Q B hηmem
  let : IsFiniteMeasure (volume.restrict O) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hOc.measure_lt_top
  have hcoef :=
    normalized_cutoff_source_memLp (E := E) (a := a) (b := b) (O := O)
      (η := η) (S := S) (r := r) hO hOc hη hηc hS hSsub hr hrne U F P
  obtain ⟨hC, hQ, hB, herr⟩ := hcoef
  have hI : Ioo a b ×ˢ O ⊆ S :=
    (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hSsub
  have hfixed : ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ O →
      (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν) =
        (∑ j, ∫ p, P j p * fderiv ℝ (fun z => φ z / r z) p
          (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, C p * φ p ∂ν := by
    intro φ hφ hφc hφs
    exact DifferentialGeometry.Analysis.Sobolev.integral_fderiv_eq_of_weighted_identity
      (isOpen_Ioo.prod hO) (1, 0)
      ((Lp.memLp U).integrable (by norm_num)).locallyIntegrable
      ((Lp.memLp F).integrable (by norm_num)).locallyIntegrable
      (hr.mono hI) (fun p hp => hrne p (hI hp))
      (fun ψ => ∑ j, ∫ p, P j p * fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂ν)
      hweak hφ hφc hφs
  have hdual := exists_chart_dual_raw R D hB hQ
  obtain ⟨ℓ, hℓ, hℓv⟩ := hdual
  let mass := weightedChartMass R hηmem
  have htensor := native_cutoff_tensor_test g α hO hOc hOs hη hηc hηs
    hS hSsub hr hrne U P hC hQ herr hfixed
  have htime := exists_timeH1_dual_of_tensor_integrals_on
    (ν := volume.restrict O) (X := TensorH1Compl g 0 0) (S := SmoothCcTensorH1 g 0 0)
    hab μ rfl (smoothToTensorH1Compl g 0 0) (denseRange_smoothToTensorH1Compl g 0 0)
    (mass.comp_memLp v) (Lp.memLp ℓ)
    (W := fun p => η p.2 * U p) (B := B) (Q := Q)
    (R := fun s => R (smoothToTensorH1Compl g 0 0 s))
    (D := fun s j => D j (smoothToTensorH1Compl g 0 0 s))
    (fun τ s => by
      subst U
      exact weightedChartMass_tensor R hηmem v τ (smoothToTensorH1Compl g 0 0 s))
    (fun τ s => hℓ τ (smoothToTensorH1Compl g 0 0 s)) htensor
  obtain ⟨w, hw, hdw⟩ := htime
  exact ⟨hQ, hB, ℓ, w, hw.symm, hdw, hℓv⟩

private lemma nativeNirenberg_partial (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (k j : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O) (a : TensorH1Compl g 0 0) :
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let D := scalarChartPartial g α hO hOc hOs
    (D j (nativeNirenbergCLM g α hO hOc hOs hη hηc k h hroom a) : Eucl → ℝ)
      =ᵐ[volume.restrict O] diffQuot k (-h) (fun x => η x ^ 2 * diffQuot k h (D j a) x +
        2 * η x * fderiv ℝ η x (EuclideanSpace.single j 1) * diffQuot k h (R a) x) := by
  intro R D
  let L := nativeNirenbergCLM g α hO hOc hOs hη hηc k h hroom
  let G := diffQuot k (-h) (fun x => η x ^ 2 * diffQuot k h (D j a) x +
    2 * η x * fderiv ℝ η x (EuclideanSpace.single j 1) * diffQuot k h (R a) x)
  have hGp : MemLp G 2 volume := memLp_nirenbergTestFunction_partial_local hO
    (Lp.memLp (R a)) (Lp.memLp (D j a)) k j h hη hηc hroom
  have hG := hasWeakPartialDeriv_nirenbergTestFunction_local hO
    (Lp.memLp (R a)) (Lp.memLp (D j a)) k j h
    (scalarChartPartial_hasWeakPartialDeriv g α hO hOc hOs a j) hη hηc hroom
  have hG' : DeGiorgi.HasWeakPartialDeriv j G (R (L a)) O :=
    (hG.restrict hO (subset_univ _)).congr_ae
      (nativeNirenberg_spec g α hO hOc hOs hη hηc k h hroom a).1.symm EventuallyEq.rfl
  exact DeGiorgi.HasWeakPartialDeriv.ae_eq hO
    (scalarChartPartial_hasWeakPartialDeriv g α hO hOc hOs (L a) j) hG'
    ((Lp.memLp (D j (L a))).locallyIntegrable (by norm_num))
    ((hGp.restrict O).locallyIntegrable (by norm_num))

private lemma nativeNirenberg_flux (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (k i j : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O) (a : TensorH1Compl g 0 0)
    (A : Eucl → ℝ) (hA : MemLp A ∞ (volume.restrict O)) :
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let D := scalarChartPartial g α hO hOc hOs
    let L := nativeNirenbergCLM g α hO hOc hOs hη hηc k h hroom;
    -(∫ x in O, D i a x * A x * D j (L a) x) =
      ∫ x, (translate k h A x * diffQuot k h (D i a) x +
        diffQuot k h A x * D i a x) * (η x ^ 2 * diffQuot k h (D j a) x +
          2 * η x * fderiv ℝ η x (EuclideanSpace.single j 1) * diffQuot k h (R a) x) := by
  intro R D L
  have hflux := integral_coefficient_mul_nirenberg_flux_eq_local hO.measurableSet
    (hA.fun_mul (r := 2) (Lp.memLp (D i a))) (Lp.memLp (R a))
    (Lp.memLp (D j a)) hη hηc k j h hroom
  apply Eq.trans ?_ hflux
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [nativeNirenberg_partial g α hO hOc hOs hη hηc k j h hroom a] with x hx
  rw [hx]
  ring

private lemma nativeNirenberg_coercivity (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Eucl → ℝ)
    (hA : ∀ i j, ContinuousOn (A i j) (closure O))
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O) (a : TensorH1Compl g 0 0)
    (hηb : ∀ x, |η x| ≤ 1) {lam L : ℝ} (hlam : 0 < lam) (hL : 0 ≤ L)
    (hcoer : ∀ x ∈ O, ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
      lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j x * ξ i * ξ j)
    (hAL : ∀ i j x, x ∈ tsupport η →
      |translate k h (A i j) x| ≤ L ∧ |diffQuot k h (A i j) x| ≤ L)
    (hηd : ∀ j x, x ∈ tsupport η → |fderiv ℝ η x (EuclideanSpace.single j 1)| ≤ L) :
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let D := scalarChartPartial g α hO hOc hOs
    let N := nativeNirenbergCLM g α hO hOc hOs hη hηc k h hroom
    let d : ℝ := Module.finrank ℝ E
    let ε := lam / (2 * (3 * d + 1))
    let Cg := d * ((4 * ε)⁻¹ * L^2 + L^4) + d * (L^2 / 2) + L^2 / 2
    let Cw := d^2 * (ε⁻¹ * L^4 + 1) + d^2 * ((4 * ε)⁻¹ * L^2 + 1/2) +
      d * ((4 * ε)⁻¹ * L^2 + 1/2)
    let C := max 0 (max Cg Cw)
    0 ≤ C ∧ lam / 2 * (∑ i, ∫ x, (η x * diffQuot k h (D i a) x)^2) ≤
      -(∑ i, ∑ j, ∫ x in O, D i a x * A i j x * D j (N a) x) +
      C * ((∑ i, ∫ x in tsupport η, (D i a x)^2) +
        ∫ x in tsupport η, (diffQuot k h (R a) x)^2) := by
  intro R D N d ε Cg Cw C
  have hz (x : Eucl) : |translate k h (fun _ : Eucl => (0 : ℝ)) x| ≤ L ∧
      |diffQuot k h (fun _ : Eucl => (0 : ℝ)) x| ≤ L := by
    change |(0 : ℝ)| ≤ L ∧ |diffQuot k h (0 : Eucl → ℝ) x| ≤ L
    simpa only [diffQuot_zero, Pi.zero_apply, abs_zero] using And.intro hL hL
  have hflux := integral_nirenberg_flux_lower_bound_local hO.measurableSet (Lp.memLp (R a))
    (fun i => Lp.memLp (D i a)) (fun i j => (hA i j).mono subset_closure)
    (R := fun _ _ _ => 0) (fun _ _ => continuousOn_const)
    (B := fun _ _ => 0) (fun _ => continuousOn_const) hη hηc hηb hlam hcoer k h 0 hroom
    hAL (fun _ _ x _ => hz x) (fun _ x _ => hz x) hηd
  have htzero : translate k h (fun _ : Eucl => (0 : ℝ)) = (0 : Eucl → ℝ) := rfl
  have hzero : diffQuot k h (fun _ : Eucl => (0 : ℝ)) = (0 : Eucl → ℝ) := diffQuot_zero k h
  simp only [htzero, hzero, Pi.zero_apply, zero_mul, add_zero,
    integral_zero, Finset.sum_const_zero, sub_zero, abs_zero] at hflux
  refine ⟨hflux.1, ?_⟩
  have heq : (∑ i, ∑ j, ∫ x,
      (translate k h (A i j) x * diffQuot k h (D i a) x +
        diffQuot k h (A i j) x * D i a x) * (η x ^ 2 * diffQuot k h (D j a) x +
          2 * η x * fderiv ℝ η x (EuclideanSpace.single j 1) * diffQuot k h (R a) x)) =
      -(∑ i, ∑ j, ∫ x in O, D i a x * A i j x * D j (N a) x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact (nativeNirenberg_flux g α hO hOc hOs hη hηc k i j h hroom a (A i j)
      ((hA i j).memLp_top_of_subset_isCompact hOc hO.measurableSet subset_closure)).symm
  rw [heq] at hflux
  exact hflux.2

private lemma native_chart_error_bound (g : SmoothRiemannianMetric I M) (α : M)
    {O O' O'' : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hO' : IsOpen O') (hO'' : IsOpen O'') (hO'c : IsCompact (closure O'))
    (hO'O : closure O' ⊆ O) (hO''c : IsCompact (closure O''))
    {η : Eucl → ℝ} (hηs : tsupport η ⊆ O'')
    {r : ℝ} (hr : 0 < r) (hroom : Metric.cthickening r (closure O'') ⊆ O') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin (Module.finrank ℝ E)) (h : ℝ), |h| ≤ r →
      ∀ a : TensorH1Compl g 0 0,
      let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
      let D := scalarChartPartial g α hO hOc hOs
      (∑ i, ∫ x in tsupport η, (D i a x)^2) +
        (∫ x in tsupport η, (diffQuot k h (R a) x)^2) ≤ C * ‖a‖^2 := by
  classical
  let D := scalarChartPartial g α hO hOc hOs
  let C := ∑ i, ‖D i‖ ^ 2
  refine ⟨2 * C, by positivity, ?_⟩
  intro k h hh a R D'
  have hO''O' : O'' ⊆ O' := subset_closure.trans
    ((Metric.self_subset_cthickening _).trans hroom)
  have hO''O : O'' ⊆ O := hO''O'.trans (subset_closure.trans hO'O)
  have hηO : tsupport η ⊆ O := hηs.trans hO''O
  have hpart (i) : (∫ x in tsupport η, (D i a x)^2) ≤ ‖D i‖^2 * ‖a‖^2 := by
    have hp := (Lp.memLp (D i a)).mono_measure (Measure.restrict_mono hηO le_rfl)
    rw [integral_sq_eq_norm_sq hp]
    have hn : (eLpNorm (D i a) 2 (volume.restrict (tsupport η))).toReal ≤ ‖D i‖ * ‖a‖ :=
      (ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
        (eLpNorm_mono_measure _ (Measure.restrict_mono hηO le_rfl))).trans
        ((Lp.norm_def _).symm.le.trans ((D i).le_opNorm a))
    simpa only [mul_pow] using
      (sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hn
  have hroom' : Metric.cthickening |h| O'' ⊆ O :=
    (Metric.cthickening_subset_of_subset _ subset_closure).trans
      ((Metric.cthickening_mono hh _).trans (hroom.trans (subset_closure.trans hO'O)))
  have hdq := memLp_diffQuot_restrict hO.measurableSet hO''.measurableSet
    (Lp.memLp (R a)) k h hroom'
  have hb := eLpNorm_diffQuot_le_eLpNorm_weakPartial_local hO hO' hO'' hO'c hO'O hO''c
    (Lp.memLp (R a)) (Lp.memLp (D k a)) k
    (scalarChartPartial_hasWeakPartialDeriv g α hO hOc hOs a k) hr hroom hh
  have hn : (eLpNorm (diffQuot k h (R a)) 2 (volume.restrict (tsupport η))).toReal ≤
      ‖D k‖ * ‖a‖ := by
    apply (ENNReal.toReal_mono (Lp.memLp (D k a)).eLpNorm_ne_top ?_).trans
      ((Lp.norm_def _).symm.le.trans ((D k).le_opNorm a))
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hηs le_rfl)).trans
      (hb.trans (eLpNorm_mono_measure _
        (Measure.restrict_mono (subset_closure.trans hO'O) le_rfl)))
  have hdqb : (∫ x in tsupport η, (diffQuot k h (R a) x)^2) ≤ ‖D k‖^2 * ‖a‖^2 := by
    rw [integral_sq_eq_norm_sq (hdq.mono_measure (Measure.restrict_mono hηs le_rfl))]
    simpa only [mul_pow] using
      (sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hn
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpart i)
  rw [← Finset.sum_mul] at hsum
  have hk : ‖D k‖^2 ≤ C := Finset.single_le_sum (fun i _ => sq_nonneg ‖D i‖)
    (Finset.mem_univ k)
  exact (add_le_add hsum (hdqb.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg ‖a‖)))).trans_eq
    (by change C * ‖a‖ ^ 2 + C * ‖a‖ ^ 2 = _; ring)

private lemma nativeNirenberg_source (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O) (a : TensorH1Compl g 0 0)
    (f : Eucl → ℝ) (hf : MemLp f 2 (volume.restrict O))
    (hηb : ∀ x, |η x| ≤ 1) {L : ℝ}
    (hηd : ∀ x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ L)
    {ε : ℝ} (hε : 0 < ε) :
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let D := scalarChartPartial g α hO hOc hOs
    let N := nativeNirenbergCLM g α hO hOc hOs hη hηc k h hroom
    |∫ x in O, f x * R (N a) x| ≤
      ε * (∑ i, ∫ x, (η x * diffQuot k h (D i a) x)^2) +
      (2 * ε)⁻¹ * (∫ x in O, f x ^ 2) +
      4 * ε * L^2 * (∫ x in tsupport η, (diffQuot k h (R a) x)^2) := by
  intro R D N
  have heq : (∫ x in O, f x * R (N a) x) =
      ∫ x in O, f x * nirenbergTestFunction k h η (R a) x := by
    apply integral_congr_ae
    filter_upwards [(nativeNirenberg_spec g α hO hOc hOs hη hηc k h hroom a).1] with x hx
    exact congrArg (fun y : ℝ => f x * y) hx
  rw [heq]
  have hs := abs_integral_mul_nirenbergTestFunction_le_local hO (Lp.memLp (R a))
    (Lp.memLp (D k a)) hf k (scalarChartPartial_hasWeakPartialDeriv g α hO hOc hOs a k)
    hη hηc hηb hηd hε h hroom
  apply hs.trans
  apply add_le_add_left
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hε.le
  exact Finset.single_le_sum
    (f := fun i => ∫ x, (η x * diffQuot k h (D i a) x)^2)
    (fun i _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ k)

section TimeEnergy

private theorem native_integral_time_shift_weight
    (a b : ℝ) (ζ g : ℝ → ℝ) :
    (∫ s, ζ s * g (a + s) ∂timeMeasure (b - a)) =
      ∫ t in Icc a b, ζ (t - a) * g t := by
  have hshift : MeasurePreserving (fun s : ℝ => a + s)
      (timeMeasure (b - a)) (volume.restrict (Icc a b)) := by
    have h := (measurePreserving_add_right volume a).restrict_image_emb
      (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding (Icc (0 : ℝ) (b - a))
    simpa only [timeMeasure, image_add_const_Icc, zero_add, sub_add_cancel, add_comm a] using h
  simpa only [add_sub_cancel_left] using
    hshift.integral_comp (Homeomorph.addLeft a).isClosedEmbedding.measurableEmbedding
      (fun t => ζ (t - a) * g t)

private theorem native_integral_time_shift
    (a b : ℝ) (g : ℝ → ℝ) :
    (∫ s, g (a + s) ∂timeMeasure (b - a)) = ∫ t in Icc a b, g t := by
  simpa only [one_mul] using native_integral_time_shift_weight a b (fun _ => 1) g

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem native_integral_neg_bilinear_comp_le_on
    {a b : ℝ} (hab : a ≤ b) (μ : Measure ℝ) (hμ : μ = volume.restrict (Icc a b))
    (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) μ)
    {CF : ℝ} (hCF : ∀ᵐ t ∂μ, ‖F t‖ ≤ CF)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (u : Lp X 2 μ)
    (ℓ β : Lp (X →L[ℝ] ℝ) 2 μ)
    (w : timeH1 (X →L[ℝ] ℝ) (b - a))
    (hwmass : w.toFun =ᵐ[timeMeasure (b - a)] fun s => B (u (a + s)))
    (hwderiv : w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s))
    (hpair : ∀ z : Lp X 2 μ,
      (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) -
        ∫ t, F t (u t) (z t) ∂μ)
    (L : X →L[ℝ] X)
    (hBL : (-(B.bilinearComp (ContinuousLinearMap.id ℝ X) L)).flip =
      -(B.bilinearComp (ContinuousLinearMap.id ℝ X) L))
    (hBLpos : ∀ x, 0 ≤ -(B x (L x)))
    {ζ : ℝ → ℝ} (hζsmooth : ContDiff ℝ 1 ζ)
    (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ) (hζ0 : ζ 0 = 0) (hζb : ζ (b - a) = 0) :
    (∫ t, ζ (t - a) * -(F t (u t) (L (u t))) ∂μ) ≤
      (3 * (K : ℝ) / 2) * (∫ t, -(B (u t) (L (u t))) ∂μ) +
        ∫ t, ζ (t - a) * -(β t (L (u t))) ∂μ := by
  have he := integral_neg_bilinear_comp_le_of_timeH1_mass_dual_integral_on hab μ hμ
    F hF hCF B u ℓ β w hwmass hwderiv hpair L hBL hBLpos
    hζsmooth hζ hζpos hζlip hζ0 hζb
  rw [native_integral_time_shift_weight a b ζ (fun t => -(F t (u t) (L (u t)))),
    native_integral_time_shift a b (fun t => -(B (u t) (L (u t)))),
    native_integral_time_shift_weight a b ζ (fun t => -(β t (L (u t))))] at he
  simpa only [hμ] using he

private theorem native_integral_energy_le_of_coercivity
    {a b : ℝ} (hab : a ≤ b) (μ : Measure ℝ) (hμ : μ = volume.restrict (Icc a b))
    (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) μ)
    {CF : ℝ} (hCF : ∀ᵐ t ∂μ, ‖F t‖ ≤ CF)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (u : Lp X 2 μ)
    (ℓ β : Lp (X →L[ℝ] ℝ) 2 μ)
    (w : timeH1 (X →L[ℝ] ℝ) (b - a))
    (hwmass : w.toFun =ᵐ[timeMeasure (b - a)] fun s => B (u (a + s)))
    (hwderiv : w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s))
    (hpair : ∀ z : Lp X 2 μ,
      (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) -
        ∫ t, F t (u t) (z t) ∂μ)
    (L : X →L[ℝ] X)
    (hBL : (-(B.bilinearComp (ContinuousLinearMap.id ℝ X) L)).flip =
      -(B.bilinearComp (ContinuousLinearMap.id ℝ X) L))
    (hBLpos : ∀ x, 0 ≤ -(B x (L x)))
    {ζ : ℝ → ℝ} (hζsmooth : ContDiff ℝ 1 ζ)
    (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ) (hζ0 : ζ 0 = 0) (hζb : ζ (b - a) = 0)
    {E P : ℝ → ℝ} (hE : Integrable E μ) {lam C0 C1 Cf Cr : ℝ} (hlam : 0 < lam)
    (hcoer : ∀ᵐ t ∂μ, lam / 2 * E t ≤ -(F t (u t) (L (u t))) + C0 * ‖u t‖^2)
    (hmass : ∀ x, -(B x (L x)) ≤ C1 * ‖x‖^2)
    (hsource : |∫ t, ζ (t - a) * β t (L (u t)) ∂μ| ≤
      lam / 4 * (∫ t, ζ (t - a) * E t ∂μ) +
        Cf * (∫ t, ζ (t - a) * P t ∂μ) + Cr * (∫ t, ζ (t - a) * ‖u t‖^2 ∂μ)) :
    (∫ t, ζ (t - a) * E t ∂μ) ≤ (4 / lam) *
      ((3 * (K : ℝ) / 2) * C1 * (∫ t, ‖u t‖^2 ∂μ) +
        (C0 + Cr) * (∫ t, ζ (t - a) * ‖u t‖^2 ∂μ) +
          Cf * (∫ t, ζ (t - a) * P t ∂μ)) := by
  have he := native_integral_neg_bilinear_comp_le_on hab μ hμ F hF hCF B u ℓ β w
    hwmass hwderiv hpair L hBL hBLpos hζsmooth hζ hζpos hζlip hζ0 hζb
  have hshift : MeasurePreserving (fun t : ℝ => t - a) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-a)
  have hχ : MemLp (fun t => ζ (t - a)) ∞ μ := by
    rw [hμ]
    exact (hζ.comp_measurePreserving hshift).restrict _
  have hχpos : ∀ᵐ t ∂μ, 0 ≤ ζ (t - a) := by
    rw [hμ]
    exact (hshift.quasiMeasurePreserving.ae hζpos).filter_mono (ae_mono Measure.restrict_le_self)
  have huI : Integrable (fun t => ‖u t‖^2) μ := (Lp.memLp u).norm.integrable_sq
  have hLE : MemLp (fun t => L (u t)) 2 μ := (Lp.memLp u).continuousLinearMap_comp L
  have hFI : Integrable (fun t => -(F t (u t) (L (u t)))) μ :=
    (integrable_bilinear_of_apply_aestronglyMeasurable F hF hCF
      (Lp.memLp u) hLE).neg
  have hBI : Integrable (fun t => -(B (u t) (L (u t)))) μ :=
    (integrable_bilinear_of_apply_aestronglyMeasurable (fun _ => B)
      (fun _ _ => aestronglyMeasurable_const) (Eventually.of_forall fun _ => le_rfl)
      (Lp.memLp u) hLE).neg
  have hmassI := integral_mono_ae hBI (huI.const_mul C1)
    (Eventually.of_forall fun t => hmass (u t))
  rw [integral_const_mul] at hmassI
  have hcoerI := integral_mono_ae ((hE.mul_of_top_right hχ).const_mul (lam / 2))
    ((hFI.mul_of_top_right hχ).add ((huI.mul_of_top_right hχ).const_mul C0))
      (by
        filter_upwards [hcoer, hχpos] with t ht hζt
        simpa only [Pi.mul_apply, Pi.add_apply, mul_add, mul_assoc, mul_left_comm (ζ (t - a))]
          using mul_le_mul_of_nonneg_left ht hζt)
  simp only [Pi.mul_apply, Pi.add_apply] at hcoerI
  have hsum : (∫ t, ζ (t - a) * -(F t (u t) (L (u t))) +
      C0 * (ζ (t - a) * ‖u t‖^2) ∂μ) =
      (∫ t, ζ (t - a) * -(F t (u t) (L (u t))) ∂μ) +
        C0 * (∫ t, ζ (t - a) * ‖u t‖^2 ∂μ) := by
    rw [integral_add (show Integrable (fun t => ζ (t - a) * -(F t (u t) (L (u t)))) μ from
      hFI.mul_of_top_right hχ)
      (show Integrable (fun t => C0 * (ζ (t - a) * ‖u t‖^2)) μ from
        (huI.mul_of_top_right hχ).const_mul C0), integral_const_mul]
  rw [hsum, integral_const_mul] at hcoerI
  have hnegative : (∫ t, ζ (t - a) * -(β t (L (u t))) ∂μ) ≤
      |∫ t, ζ (t - a) * β t (L (u t)) ∂μ| := by
    simpa only [mul_neg, integral_neg] using
      neg_le_abs (∫ t, ζ (t - a) * β t (L (u t)) ∂μ)
  have hmassbound := mul_le_mul_of_nonneg_left hmassI (show 0 ≤ 3 * (K : ℝ) / 2 by positivity)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hlam).mpr
  have hb : lam * (∫ t, ζ (t - a) * E t ∂μ) ≤
      4 * ((3 * (K : ℝ) / 2) * C1 * (∫ t, ‖u t‖^2 ∂μ) +
        (C0 + Cr) * (∫ t, ζ (t - a) * ‖u t‖^2 ∂μ) +
          Cf * (∫ t, ζ (t - a) * P t ∂μ)) := by
    nlinarith only [he, hcoerI, hnegative, hsource, hmassbound]
  nlinarith only [hb]

end TimeEnergy

private lemma native_chart_error_bound_exists (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ Metric.cthickening δ (tsupport η) ⊆ O ∧
      ∀ (k : Fin (Module.finrank ℝ E)) (h : ℝ), |h| ≤ δ → ∀ a : TensorH1Compl g 0 0,
      let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
      let D := scalarChartPartial g α hO hOc hOs
      (∑ i, ∫ x in tsupport η, (D i a x)^2) +
        (∫ x in tsupport η, (diffQuot k h (R a) x)^2) ≤ C * ‖a‖^2 := by
  obtain ⟨O', hO', hs', hO'O, hc'⟩ := exists_open_between_and_isCompact_closure hηc hO hηs
  obtain ⟨O'', hO'', hs'', hO''O', hc''⟩ :=
    exists_open_between_and_isCompact_closure hηc hO' hs'
  obtain ⟨δ, hδ, hroom⟩ := hc''.exists_cthickening_subset_open hO' hO''O'
  have hδO : Metric.cthickening δ (tsupport η) ⊆ O :=
    (Metric.cthickening_subset_of_subset δ (hs''.trans subset_closure)).trans
      (hroom.trans (subset_closure.trans hO'O))
  obtain ⟨C, hC, hbound⟩ := native_chart_error_bound g α hO hOc hOs
    hO' hO'' hc' hO'O hc'' hs'' hδ hroom
  exact ⟨δ, hδ, C, hC, hδO, hbound⟩

private lemma nativeNirenberg_uniform_coercivity (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {J : Set ℝ} (hJ : IsCompact J)
    (A : ℝ → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Eucl → ℝ)
    (hA : ∀ t ∈ J, ∀ i j, ContinuousOn (A t i j) (closure O))
    (hAd : ∀ t ∈ J, ∀ i j, DifferentiableOn ℝ (A t i j) O)
    (hAc : ∀ i j, ContinuousOn (fun p : ℝ × Eucl => A p.1 i j p.2) (J ×ˢ O))
    (hAD : ∀ i j, ContinuousOn (fun p : ℝ × Eucl => fderiv ℝ (A p.1 i j) p.2) (J ×ˢ O))
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ O) (hηb : ∀ x, |η x| ≤ 1) {lam : ℝ} (hlam : 0 < lam)
    (hcoer : ∀ t ∈ J, ∀ x ∈ O, ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
      lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A t i j x * ξ i * ξ j) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ hroom : Metric.cthickening δ (tsupport η) ⊆ O,
      ∀ t ∈ J, ∀ (k : Fin (Module.finrank ℝ E)) (h : ℝ) (hh : |h| ≤ δ)
        (a : TensorH1Compl g 0 0),
      let D := scalarChartPartial g α hO hOc hOs
      let N := nativeNirenbergCLM g α hO hOc hOs hη hηc k h
        ((Metric.cthickening_mono hh _).trans hroom)
      lam / 2 * (∑ i, ∫ x, (η x * diffQuot k h (D i a) x)^2) ≤
        -(∑ i, ∑ j, ∫ x in O, D i a x * A t i j x * D j (N a) x) + C * ‖a‖^2 := by
  classical
  have hcoeff := exists_uniform_translate_diffQuot_bound_on_compact_family
    (c := fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
      fun t => A t ij.1 ij.2)
    hJ hO hηc hηs (fun ij t ht => hAd t ht ij.1 ij.2)
    (fun ij => hAc ij.1 ij.2) (fun ij => hAD ij.1 ij.2)
  obtain ⟨δ₁, hδ₁, L₁, hL₁, hroom₁, hcoeff⟩ := hcoeff
  obtain ⟨δ₂, hδ₂, C₀, hC₀, _, herr⟩ := native_chart_error_bound_exists g α hO hOc hOs hηc hηs
  obtain ⟨L₂, hL₂⟩ := hηc.exists_bound_of_continuousOn
    (hη.continuous_fderiv (by simp)).continuousOn
  let L := max L₁ L₂
  let d : ℝ := Module.finrank ℝ E
  let ε := lam / (2 * (3 * d + 1))
  let Cg := d * ((4 * ε)⁻¹ * L^2 + L^4) + d * (L^2 / 2) + L^2 / 2
  let Cw := d^2 * (ε⁻¹ * L^4 + 1) + d^2 * ((4 * ε)⁻¹ * L^2 + 1/2) +
    d * ((4 * ε)⁻¹ * L^2 + 1/2)
  let C := max 0 (max Cg Cw)
  have hC : 0 ≤ C := le_max_left _ _
  have hroom : Metric.cthickening (min δ₁ δ₂) (tsupport η) ⊆ O :=
    (Metric.cthickening_mono (min_le_left _ _) _).trans hroom₁
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, C * C₀, mul_nonneg hC hC₀, hroom, ?_⟩
  intro t ht k h hh a D N
  have hηd (j) (x) (hx : x ∈ tsupport η) :
      |fderiv ℝ η x (EuclideanSpace.single j 1)| ≤ L := by
    calc
      _ = ‖fderiv ℝ η x (EuclideanSpace.single j 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ η x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := (fderiv ℝ η x).le_opNorm _
      _ = ‖fderiv ℝ η x‖ := by rw [PiLp.norm_single, norm_one, mul_one]
      _ ≤ L₂ := hL₂ x hx
      _ ≤ L := le_max_right _ _
  have hc := nativeNirenberg_coercivity g α hO hOc hOs (A t) (hA t ht) hη hηc k h
    ((Metric.cthickening_mono hh _).trans hroom) a hηb hlam
    (hL₁.trans (le_max_left _ _)) (hcoer t ht)
    (fun i j x hx => ⟨((hcoeff (i, j) t ht k h (hh.trans (min_le_left _ _)) x hx).1).trans
      (le_max_left _ _), ((hcoeff (i, j) t ht k h (hh.trans (min_le_left _ _)) x hx).2).trans
      (le_max_left _ _)⟩) hηd
  apply hc.2.trans
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left (herr k h (hh.trans (min_le_right _ _)) a) hC).trans_eq
    (mul_assoc _ _ _).symm

omit [FiniteDimensional ℝ E] in
private lemma diffQuot_zero_off_cthickening {K : Set Eucl} {f : Eucl → ℝ}
    (hf : support f ⊆ K) (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    {x : Eucl} (hx : x ∉ Metric.cthickening |h| K) : diffQuot k h f x = 0 := by
  have hfx : f x = 0 := by
    by_contra hh
    exact hx (Metric.self_subset_cthickening _ (hf hh))
  have hfy : f (x + h • EuclideanSpace.single k 1) = 0 := by
    by_contra hh
    apply hx
    refine Metric.mem_cthickening_of_dist_le _ (x + h • EuclideanSpace.single k 1) |h| K
      (hf hh) ?_
    simp [dist_eq_norm, norm_smul]
  by_cases hh : h = 0
  · simp only [hh, diffQuot_zero_h, Pi.zero_apply]
  · rw [diffQuot_apply_of_ne k hh, hfx, hfy, sub_self, zero_div]

private lemma nativeNirenberg_partial_cutoff (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (k j : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O) (a : TensorH1Compl g 0 0)
    (χ : Eucl → ℝ) (hχ : ∀ x ∈ Metric.cthickening |h| (tsupport η), χ x = 1) :
    let D := scalarChartPartial g α hO hOc hOs
    let N := nativeNirenbergCLM g α hO hOc hOs hη hηc k h hroom
    (fun x => χ x * D j (N a) x) =ᵐ[volume.restrict O] (D j (N a) : Eucl → ℝ) := by
  intro D N
  let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
  let f := fun x => η x ^ 2 * diffQuot k h (D j a) x +
    2 * η x * fderiv ℝ η x (EuclideanSpace.single j 1) * diffQuot k h (R a) x
  have hf : support f ⊆ tsupport η := by
    intro x hx
    by_contra hηx
    apply hx
    simp only [f, image_eq_zero_of_notMem_tsupport hηx, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul, add_zero]
  filter_upwards [nativeNirenberg_partial g α hO hOc hOs hη hηc k j h hroom a] with x hx
  by_cases ht : x ∈ Metric.cthickening |h| (tsupport η)
  · rw [hχ x ht, one_mul]
  · have hfzero : diffQuot k (-h) f x = 0 :=
      diffQuot_zero_off_cthickening hf k (-h) (by simpa only [abs_neg] using ht)
    change D j (N a) x = diffQuot k (-h) f x at hx
    rw [hx, hfzero, mul_zero]

private lemma nativeNirenberg_cutoff_form (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O) (a : TensorH1Compl g 0 0)
    (χ : Eucl → ℝ) (hχ : ∀ x ∈ Metric.cthickening |h| (tsupport η), χ x = 1)
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Eucl → ℝ) :
    let D := scalarChartPartial g α hO hOc hOs
    let N := nativeNirenbergCLM g α hO hOc hOs hη hηc k h hroom
    (∑ i, ∑ j, ∫ x in O, D i a x * (χ x * A i j x) * D j (N a) x) =
      ∑ i, ∑ j, ∫ x in O, D i a x * A i j x * D j (N a) x := by
  intro D N
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards [nativeNirenberg_partial_cutoff g α hO hOc hOs hη hηc k j h hroom a χ hχ]
    with x hx
  calc
    _ = (D i a x * A i j x) * (χ x * D j (N a) x) := by ring
    _ = _ := by rw [hx]

private lemma principal_form_pairing {X Y J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace Y] [Fintype J]
    {μ : Measure ℝ} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (D : J → X →L[ℝ] Lp ℝ 2 ν) (A : J → J → ℝ × Y → ℝ)
    (hA : ∀ i j, MemLp (A i j) ∞ (μ.prod ν))
    (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ t u v, F t u v = ∑ i, ∑ j, ∫ x, D i u x * A i j (t, x) * D j v x ∂ν)
    (v z : Lp X 2 μ) :
    let U := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ((D i).compLpL 2 μ v)
    let Z := fun j => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ((D j).compLpL 2 μ z)
    Integrable (fun t => F t (v t) (z t)) μ ∧
      (∫ t, F t (v t) (z t) ∂μ) = ∑ j, ∫ p, (∑ i, A i j p * U i p) * Z j p ∂μ.prod ν := by
  classical
  intro U Z
  have hm := exists_lp_flux_of_bilinear_integral D A hA F hF v
  obtain ⟨M, hM, hv⟩ := hm
  have hUs (i) : ∀ᵐ t ∂μ, (fun x => U i (t, x)) =ᵐ[ν] (D i (v t) : Y → ℝ) :=
    Lp.uncurry_compLpL_coeFn (𝕜 := ℝ) (by norm_num) (D i) v
  have hZs (j) : ∀ᵐ t ∂μ, (fun x => Z j (t, x)) =ᵐ[ν] (D j (z t) : Y → ℝ) :=
    Lp.uncurry_compLpL_coeFn (𝕜 := ℝ) (by norm_num) (D j) z
  have hraw (j) : MemLp (fun p => ∑ i, A i j p * U i p) 2 (μ.prod ν) :=
    memLp_finsetSum Finset.univ fun i _ => (hA i j).fun_mul (r := 2) (Lp.memLp (U i))
  refine ⟨(hv z).1, (hv z).2.trans ?_⟩
  apply Finset.sum_congr rfl
  intro j _
  have hi : Integrable (fun p : ℝ × Y => (∑ i, A i j p * U i p) * Z j p) (μ.prod ν) :=
    (hraw j).integrable_mul (Lp.memLp (Z j))
  calc
    _ = ∫ t, ∫ x, (∑ i, A i j (t, x) * U i (t, x)) * Z j (t, x) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hM j, ae_all_iff.mpr hUs, hZs j] with t hMt hUt hZt
      apply integral_congr_ae
      filter_upwards [hMt, ae_all_iff.mpr hUt, hZt] with x hMx hUx hZx
      rw [hMx, hZx]
      congr 1
      exact Finset.sum_congr rfl fun i _ => congrArg (fun y : ℝ => A i j (t, x) * y) (hUx i).symm
    _ = _ := (integral_prod _ hi).symm

omit [FiniteDimensional ℝ E] in
private lemma exists_chart_source_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set Eucl} {μ : Measure ℝ} [SFinite μ]
    (R : X →L[ℝ] Lp ℝ 2 (volume.restrict O))
    (f : Lp ℝ 2 (μ.prod (volume.restrict O))) :
    ∃ β : Lp (X →L[ℝ] ℝ) 2 μ,
      (∀ᵐ t ∂μ, ∀ a : X, β t a = ∫ x in O, f (t, x) * R a x) ∧
      ∀ z : Lp X 2 μ, (∫ t, β t (z t) ∂μ) =
        ∫ p, f p * (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          (R.compLpL 2 μ z)) p ∂μ.prod (volume.restrict O) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (volume.restrict O)) := Lp.SecondCountableTopology
  have hcur := Lp.exists_curry (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f
  obtain ⟨ft, hft, _⟩ := hcur
  let K : Lp ℝ 2 (volume.restrict O) →L[ℝ] X →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (ContinuousLinearMap.id ℝ _) R
  let β := K.compLpL 2 μ ft
  have hb : ∀ᵐ t ∂μ, ∀ a : X, β t a = ∫ x in O, f (t, x) * R a x := by
    filter_upwards [K.coeFn_compLpL ft, hft] with t hKt hftt a
    change β t = K (ft t) at hKt
    rw [hKt]
    change inner ℝ (ft t) (R a) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hftt] with x hx
    simp only [Real.inner_apply, hx]
  refine ⟨β, hb, ?_⟩
  intro z
  let Z := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 μ z)
  have hi : Integrable (fun p => f p * Z p) (μ.prod (volume.restrict O)) :=
    (Lp.memLp f).integrable_mul (Lp.memLp Z)
  calc
    _ = ∫ t, (∫ x in O, f (t, x) * R (z t) x) ∂μ := integral_congr_ae (hb.mono fun t ht => ht (z t))
    _ = ∫ t, (∫ x in O, f (t, x) * Z (t, x)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.uncurry_compLpL_coeFn (𝕜 := ℝ) (by norm_num) R z] with t ht
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      rw [hx]
    _ = _ := (integral_prod _ hi).symm

omit [FiniteDimensional ℝ E] in
private lemma source_flux_split {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype J] {O : Set Eucl} {μ : Measure ℝ} [SFinite μ]
    (R : X →L[ℝ] Lp ℝ 2 (volume.restrict O))
    (D : J → X →L[ℝ] Lp ℝ 2 (volume.restrict O))
    (A : J → J → ℝ × Eucl → ℝ)
    (hA : ∀ i j, MemLp (A i j) ∞ (μ.prod (volume.restrict O)))
    (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ t u v, F t u v = ∑ i, ∑ j, ∫ x in O, D i u x * A i j (t, x) * D j v x)
    (v : Lp X 2 μ) (ℓ : Lp (X →L[ℝ] ℝ) 2 μ)
    (B : ℝ × Eucl → ℝ) (Q : J → ℝ × Eucl → ℝ)
    (hB : MemLp B 2 (μ.prod (volume.restrict O)))
    (hQ : ∀ j, Q j =ᵐ[μ.prod (volume.restrict O)] fun p => ∑ i, A i j p *
      (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ((D i).compLpL 2 μ v)) p)
    (hℓ : ∀ z : Lp X 2 μ, (∫ t, ℓ t (z t) ∂μ) =
      (∫ p, B p * (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 μ z)) p
        ∂μ.prod (volume.restrict O)) -
      ∑ j, ∫ p, Q j p * (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        ((D j).compLpL 2 μ z)) p ∂μ.prod (volume.restrict O)) :
    ∃ β : Lp (X →L[ℝ] ℝ) 2 μ,
      (∀ᵐ t ∂μ, ∀ a : X, β t a = ∫ x in O, B (t, x) * R a x) ∧
      ∀ z : Lp X 2 μ, (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) -
        ∫ t, F t (v t) (z t) ∂μ := by
  have hb := exists_chart_source_dual (E := E) (X := X) (O := O) (μ := μ) R (hB.toLp B)
  obtain ⟨β, hb, hp⟩ := hb
  refine ⟨β, ?_, ?_⟩
  · filter_upwards [hb, Measure.ae_ae_of_ae_prod hB.coeFn_toLp] with t ht hBt a
    rw [ht]
    apply integral_congr_ae
    filter_upwards [hBt] with x hx
    rw [hx]
  · intro z
    have hprincipal := principal_form_pairing D A hA F hF v z
    have hbeta : (∫ t, β t (z t) ∂μ) =
        ∫ p, B p * (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          (R.compLpL 2 μ z)) p ∂μ.prod (volume.restrict O) := by
      apply (hp z).trans
      apply integral_congr_ae
      filter_upwards [hB.coeFn_toLp] with p hp
      exact congrArg₂ (fun x y : ℝ => x * y) hp rfl
    have hflux : (∑ j, ∫ p, Q j p * (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        ((D j).compLpL 2 μ z)) p ∂μ.prod (volume.restrict O)) =
        ∫ t, F t (v t) (z t) ∂μ := by
      apply Eq.trans ?_ hprincipal.2.symm
      apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      filter_upwards [hQ j] with p hp
      exact congrArg₂ (fun x y : ℝ => x * y) hp rfl
    exact (hℓ z).trans (congrArg₂ (fun x y : ℝ => x - y) hbeta.symm hflux)

section WeightedIntegral

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem native_integrable_weight_bound
    {s : X → E} {G ζ : X → ℝ}
    (hs : AEStronglyMeasurable s μ) (hG : Integrable G μ)
    (hpoint : ∀ᵐ t ∂μ, ‖s t‖ ≤ G t)
    (hζ : MemLp ζ ∞ μ) (hζpos : ∀ᵐ t ∂μ, 0 ≤ ζ t) :
    Integrable (fun t => ζ t • s t) μ ∧
      ‖∫ t, ζ t • s t ∂μ‖ ≤ ∫ t, ζ t * G t ∂μ := by
  have hsint : Integrable s μ := hG.mono' hs hpoint
  refine ⟨hsint.smul_of_top_right hζ, ?_⟩
  apply norm_integral_le_of_norm_le (hG.mul_of_top_right hζ)
  filter_upwards [hpoint, hζpos] with t ht hζt
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hζt]
  exact mul_le_mul_of_nonneg_left ht hζt

private theorem native_abs_integral_weight_bound
    {s A F B ζ : X → ℝ} (ε c d : ℝ)
    (hs : AEStronglyMeasurable s μ)
    (hA : Integrable A μ) (hF : Integrable F μ) (hB : Integrable B μ)
    (hpoint : ∀ᵐ t ∂μ, |s t| ≤ ε * A t + c * F t + d * B t)
    (hζ : MemLp ζ ∞ μ) (hζpos : ∀ᵐ t ∂μ, 0 ≤ ζ t) :
    Integrable (fun t => ζ t * s t) μ ∧
      |∫ t, ζ t * s t ∂μ| ≤
        ε * (∫ t, ζ t * A t ∂μ) + c * (∫ t, ζ t * F t ∂μ) +
          d * (∫ t, ζ t * B t ∂μ) := by
  have hG : Integrable (fun t => ε * A t + c * F t + d * B t) μ :=
    ((hA.const_mul ε).add (hF.const_mul c)).add (hB.const_mul d)
  have hpoint' : ∀ᵐ t ∂μ, ‖s t‖ ≤ ε * A t + c * F t + d * B t := by
    simpa only [Real.norm_eq_abs] using hpoint
  obtain ⟨hInt, hbound⟩ := native_integrable_weight_bound
    hs hG hpoint' hζ hζpos
  simp only [smul_eq_mul, Real.norm_eq_abs] at hInt hbound
  refine ⟨hInt, hbound.trans_eq ?_⟩
  have hεA : Integrable (fun t => ε * (ζ t * A t)) μ :=
    (hA.mul_of_top_right hζ).const_mul ε
  have hcF : Integrable (fun t => c * (ζ t * F t)) μ :=
    (hF.mul_of_top_right hζ).const_mul c
  have hdB : Integrable (fun t => d * (ζ t * B t)) μ :=
    (hB.mul_of_top_right hζ).const_mul d
  have hadd : Integrable (fun t => ε * (ζ t * A t) + c * (ζ t * F t)) μ :=
    hεA.add hcF
  calc
    (∫ t, ζ t * (ε * A t + c * F t + d * B t) ∂μ) =
        ∫ t, ε * (ζ t * A t) + c * (ζ t * F t) + d * (ζ t * B t) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by ring
    _ = _ := by
      rw [integral_add hadd hdB, integral_add hεA hcF,
        integral_const_mul, integral_const_mul, integral_const_mul]

end WeightedIntegral

private lemma nativeNirenberg_integrated_source (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O)
    {L : ℝ} (hηd : ∀ x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ L)
    {μ : Measure ℝ} (v : Lp (TensorH1Compl g 0 0) 2 μ)
    (f : Lp ℝ 2 (μ.prod (volume.restrict O)))
    (β : Lp (TensorH1Compl g 0 0 →L[ℝ] ℝ) 2 μ)
    (hβ : ∀ᵐ t ∂μ, ∀ a : TensorH1Compl g 0 0, β t a = ∫ x in O, f (t, x) *
      ((chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)) a x)
    {ε : ℝ} (hε : 0 < ε) {ζ : ℝ → ℝ} (hζ : MemLp ζ ∞ μ)
    (hζpos : ∀ᵐ t ∂μ, 0 ≤ ζ t) :
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let D := scalarChartPartial g α hO hOc hOs
    let N := nativeNirenbergCLM g α hO hOc hOs hη hηc k h hroom
    |∫ t, ζ t * β t (N (v t)) ∂μ| ≤
      ε * (∫ t, ζ t * (∑ i, ∫ x, (η x * diffQuot k h (D i (v t)) x)^2) ∂μ) +
      (2 * ε)⁻¹ * (∫ t, ζ t * (∫ x in O, f (t, x)^2) ∂μ) +
      4 * ε * L^2 * (∫ t, ζ t * (∫ x in tsupport η, (diffQuot k h (R (v t)) x)^2) ∂μ) := by
  intro R D N
  have hS : Integrable (fun t => β t (N (v t))) μ :=
    memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.apply ℝ ℝ : (TensorH1Compl g 0 0) →L[ℝ]
        ((TensorH1Compl g 0 0) →L[ℝ] ℝ) →L[ℝ] ℝ).memLp_of_bilin
        (p := 2) (q := 2) (μ := μ) 1
        ((Lp.memLp v).continuousLinearMap_comp N) (Lp.memLp β))
  have hE : Integrable (fun t => ∑ i, ∫ x, (η x * diffQuot k h (D i (v t)) x)^2) μ :=
    integrable_finsetSum _ fun i _ => integrable_integral_sq_cutoff_diffQuot_comp
      hO.measurableSet (hη.continuous.memLp_of_hasCompactSupport hηc) k h hroom (D i) (Lp.memLp v)
  have hF := (Lp.memLp f).integrable_sq.integral_prod_left
  have hW := integrable_integral_sq_diffQuot_on_comp hO.measurableSet
    (isClosed_tsupport η).measurableSet k h hroom R (Lp.memLp v)
  apply (native_abs_integral_weight_bound ε ((2 * ε)⁻¹) (4 * ε * L^2)
    hS.aestronglyMeasurable hE hF hW ?_ hζ hζpos).2
  filter_upwards [hβ, (Lp.memLp f).prodMk_left (by norm_num)] with t ht hft
  rw [ht]
  exact nativeNirenberg_source g α hO hOc hOs hη hηc k h hroom (v t)
    (fun x => f (t, x)) hft hηb hηd hε

private lemma nativeNirenberg_mass_error (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O) (a : TensorH1Compl g 0 0) :
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let N := nativeNirenbergCLM g α hO hOc hOs hη hηc k h hroom;
    -inner ℝ (R a) (R (N a)) ≤ ∫ x in tsupport η, (diffQuot k h (R a) x)^2 := by
  intro R N
  rw [nativeNirenberg_mass, neg_neg]
  have heq : (∫ x, diffQuot k h (R a) x * (η x ^ 2 * diffQuot k h (R a) x)) =
      ∫ x in tsupport η, (η x * diffQuot k h (R a) x)^2 := by
    calc
      _ = ∫ x, (η x * diffQuot k h (R a) x)^2 := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_pow (by decide)])).symm
  rw [heq]
  have hd := memLp_diffQuot_restrict hO.measurableSet (isClosed_tsupport η).measurableSet
    (Lp.memLp (R a)) k h hroom
  have hm : MemLp η ∞ (volume.restrict (tsupport η)) :=
    hη.continuous.memLp_of_hasCompactSupport hηc
  apply integral_mono_ae (hm.fun_mul (r := 2) hd).integrable_sq hd.integrable_sq
  filter_upwards with x
  rw [mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg (η x)) (hηb x) 2

private lemma nativeNirenberg_time_bound (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η χ : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) (hχ : MemLp χ ∞ (volume.restrict O))
    (k : Fin (Module.finrank ℝ E)) (h : ℝ)
    (hroom : Metric.cthickening |h| (tsupport η) ⊆ O)
    (hχone : EqOn χ (fun _ => 1) (Metric.cthickening |h| (tsupport η)))
    {a b : ℝ} (hab : a ≤ b)
    (F : ℝ → TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl g 0 0 →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) (volume.restrict (Icc a b)))
    {CF : ℝ} (hCF : ∀ᵐ t ∂volume.restrict (Icc a b), ‖F t‖ ≤ CF)
    {lam C0 Ce L : ℝ} (hlam : 0 < lam)
    (hηd : ∀ x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ L) :
    let μ := volume.restrict (Icc a b)
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let D := scalarChartPartial g α hO hOc hOs
    let N := nativeNirenbergCLM g α hO hOc hOs hη hηc k h hroom
    let B := weightedChartMass R hχ
    (∀ t ∈ Icc a b, ∀ x : TensorH1Compl g 0 0,
      lam / 2 * (∑ i, ∫ y, (η y * diffQuot k h (D i x) y)^2) ≤
        -(F t x (N x)) + C0 * ‖x‖^2) →
    (∀ x : TensorH1Compl g 0 0,
      (∑ i, ∫ y in tsupport η, (D i x y)^2) +
        (∫ y in tsupport η, (diffQuot k h (R x) y)^2) ≤ Ce * ‖x‖^2) →
    ∀ (v : Lp (TensorH1Compl g 0 0) 2 μ)
      (f : Lp ℝ 2 (μ.prod (volume.restrict O)))
      (ℓ β : Lp (TensorH1Compl g 0 0 →L[ℝ] ℝ) 2 μ)
      (w : timeH1 (TensorH1Compl g 0 0 →L[ℝ] ℝ) (b - a)),
    (w.toFun =ᵐ[timeMeasure (b - a)] fun s => B (v (a + s))) →
    (w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s)) →
    (∀ z : Lp (TensorH1Compl g 0 0) 2 μ,
      (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) - ∫ t, F t (v t) (z t) ∂μ) →
    (∀ᵐ t ∂μ, ∀ x : TensorH1Compl g 0 0, β t x = ∫ y in O, f (t, y) * R x y) →
    ∀ (ζ : ℝ → ℝ) (K : ℝ≥0), ContDiff ℝ 1 ζ → MemLp ζ ∞ volume →
      (∀ᵐ t ∂volume, 0 ≤ ζ t) → LipschitzWith K ζ → ζ 0 = 0 → ζ (b - a) = 0 →
    (∫ t, ζ (t - a) * (∑ i, ∫ y, (η y * diffQuot k h (D i (v t)) y)^2) ∂μ) ≤
      (4 / lam) * ((3 * (K : ℝ) / 2) * Ce * (∫ t, ‖v t‖^2 ∂μ) +
        (C0 + lam * L^2 * Ce) * (∫ t, ζ (t - a) * ‖v t‖^2 ∂μ) +
          (2 / lam) * (∫ t, ζ (t - a) * (∫ y in O, f (t, y)^2) ∂μ)) := by
  intro μ R D N B hcoer herr v f ℓ β w hwmass hwderiv hpair hβ
    ζ K hζsmooth hζ hζpos hζlip hζ0 hζb
  have hBL : (-(B.bilinearComp (ContinuousLinearMap.id ℝ _) N)).flip =
      -(B.bilinearComp (ContinuousLinearMap.id ℝ _) N) := by
    ext x y
    change -(B y (N x)) = -(B x (N y))
    rw [weightedChartMass_nirenberg g α hO hOc hOs hη hηc hχ k h hroom hχone,
      weightedChartMass_nirenberg g α hO hOc hOs hη hηc hχ k h hroom hχone]
    exact (nativeNirenberg_symmetric_nonneg g α hO hOc hOs hη hηc k h hroom).1 y x
  have hBLpos (x) : 0 ≤ -(B x (N x)) := by
    rw [weightedChartMass_nirenberg g α hO hOc hOs hη hηc hχ k h hroom hχone]
    exact (nativeNirenberg_symmetric_nonneg g α hO hOc hOs hη hηc k h hroom).2 x
  have herr' (x) : (∫ y in tsupport η, (diffQuot k h (R x) y)^2) ≤ Ce * ‖x‖^2 :=
    (le_add_of_nonneg_left
      (Finset.sum_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _)).trans
      (herr x)
  have hmass (x) : -(B x (N x)) ≤ Ce * ‖x‖^2 := by
    rw [weightedChartMass_nirenberg g α hO hOc hOs hη hηc hχ k h hroom hχone]
    exact (nativeNirenberg_mass_error g α hO hOc hOs hη hηc hηb k h hroom x).trans (herr' x)
  let E := fun t => ∑ i, ∫ y, (η y * diffQuot k h (D i (v t)) y)^2
  have hE : Integrable E μ := integrable_finsetSum _ fun i _ =>
    integrable_integral_sq_cutoff_diffQuot_comp hO.measurableSet
      (hη.continuous.memLp_of_hasCompactSupport hηc) k h hroom (D i) (Lp.memLp v)
  have hshift : MeasurePreserving (fun t : ℝ => t - a) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-a)
  have hζ' : MemLp (fun t => ζ (t - a)) ∞ μ := (hζ.comp_measurePreserving hshift).restrict _
  have hζpos' : ∀ᵐ t ∂μ, 0 ≤ ζ (t - a) :=
    (hshift.quasiMeasurePreserving.ae hζpos).filter_mono (ae_mono Measure.restrict_le_self)
  have hsrc := nativeNirenberg_integrated_source g α hO hOc hOs hη hηc hηb k h hroom
    hηd v f β hβ (by positivity : 0 < lam / 4) hζ' hζpos'
  have hW := integrable_integral_sq_diffQuot_on_comp hO.measurableSet
    (isClosed_tsupport η).measurableSet k h hroom R (Lp.memLp v)
  have hU := (Lp.memLp v).norm.integrable_sq
  have hWU : (∫ t, ζ (t - a) * (∫ y in tsupport η, (diffQuot k h (R (v t)) y)^2) ∂μ) ≤
      Ce * (∫ t, ζ (t - a) * ‖v t‖^2 ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hW.mul_of_top_right hζ') ((hU.mul_of_top_right hζ').const_mul Ce)
    filter_upwards [hζpos'] with t ht
    exact (mul_le_mul_of_nonneg_left (herr' (v t)) ht).trans_eq (mul_left_comm _ _ _)
  have hsrc' : |∫ t, ζ (t - a) * β t (N (v t)) ∂μ| ≤
      lam / 4 * (∫ t, ζ (t - a) * E t ∂μ) +
        (2 / lam) * (∫ t, ζ (t - a) * (∫ y in O, f (t, y)^2) ∂μ) +
          (lam * L^2 * Ce) * (∫ t, ζ (t - a) * ‖v t‖^2 ∂μ) := by
    have he : (2 * (lam / 4))⁻¹ = 2 / lam := by field_simp; norm_num
    have hfour : 4 * (lam / 4) * L^2 = lam * L^2 := by ring
    rw [he, hfour] at hsrc
    exact hsrc.trans (add_le_add_right
      ((mul_le_mul_of_nonneg_left hWU (mul_nonneg hlam.le (sq_nonneg L))).trans_eq
        (mul_assoc _ _ _).symm) _)
  exact native_integral_energy_le_of_coercivity hab μ rfl F hF hCF B v ℓ β w
    hwmass hwderiv hpair N hBL hBLpos hζsmooth hζ hζpos hζlip hζ0 hζb hE hlam
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hcoer t ht (v t))
    hmass hsrc'

private lemma nativeNirenberg_interior_time_bound
    (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {η χ : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) (hχ : MemLp χ ∞ (volume.restrict O))
    {δ : ℝ} (hroom : Metric.cthickening δ (tsupport η) ⊆ O)
    (hχone : EqOn χ (fun _ => 1) (Metric.cthickening δ (tsupport η)))
    {a b c d : ℝ} (hab : a ≤ b) (hac : a < c) (hdb : d < b)
    (F : ℝ → TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl g 0 0 →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) (volume.restrict (Icc a b)))
    {CF : ℝ} (hCF : ∀ᵐ t ∂volume.restrict (Icc a b), ‖F t‖ ≤ CF)
    {lam C0 Ce : ℝ} (hlam : 0 < lam) (hC0 : 0 ≤ C0) (hCe : 0 ≤ Ce) :
    let μ := volume.restrict (Icc a b)
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let D := scalarChartPartial g α hO hOc hOs
    let B := weightedChartMass R hχ
    (∀ t ∈ Icc a b, ∀ (k : Fin (Module.finrank ℝ E)) (h : ℝ) (hh : |h| ≤ δ)
      (x : TensorH1Compl g 0 0),
      lam / 2 * (∑ i, ∫ y, (η y * diffQuot k h (D i x) y)^2) ≤
        -(F t x (nativeNirenbergCLM g α hO hOc hOs hη hηc k h
          ((Metric.cthickening_mono hh _).trans hroom) x)) + C0 * ‖x‖^2) →
    (∀ (k : Fin (Module.finrank ℝ E)) (h : ℝ), |h| ≤ δ →
      ∀ x : TensorH1Compl g 0 0,
      (∑ i, ∫ y in tsupport η, (D i x y)^2) +
        (∫ y in tsupport η, (diffQuot k h (R x) y)^2) ≤ Ce * ‖x‖^2) →
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (v : Lp (TensorH1Compl g 0 0) 2 μ)
      (f : Lp ℝ 2 (μ.prod (volume.restrict O)))
      (ℓ β : Lp (TensorH1Compl g 0 0 →L[ℝ] ℝ) 2 μ)
      (w : timeH1 (TensorH1Compl g 0 0 →L[ℝ] ℝ) (b - a)),
    (w.toFun =ᵐ[timeMeasure (b - a)] fun s => B (v (a + s))) →
    (w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s)) →
    (∀ z : Lp (TensorH1Compl g 0 0) 2 μ,
      (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) - ∫ t, F t (v t) (z t) ∂μ) →
    (∀ᵐ t ∂μ, ∀ x : TensorH1Compl g 0 0, β t x = ∫ y in O, f (t, y) * R x y) →
    ∀ (k : Fin (Module.finrank ℝ E)) (h : ℝ), |h| ≤ δ →
    (∫ t in Icc c d, (∑ i, ∫ y, (η y * diffQuot k h (D i (v t)) y)^2) ∂μ) ≤
      C * ((∫ t, ‖v t‖^2 ∂μ) + ∫ t, (∫ y in O, f (t, y)^2) ∂μ) := by
  intro μ R D B hcoer herr
  obtain ⟨L, hL⟩ := (hηc.fderiv ℝ).exists_bound_of_continuous
    (hη.continuous_fderiv (by simp))
  have hηd (k : Fin (Module.finrank ℝ E)) (y : Eucl) :
      |fderiv ℝ η y (EuclideanSpace.single k 1)| ≤ L := by
    simpa only [Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one] using
      ((fderiv ℝ η y).le_opNorm (EuclideanSpace.single k 1)).trans
        (mul_le_mul_of_nonneg_right (hL y) (norm_nonneg _))
  obtain ⟨ζ, K, hζsmooth, hζc, hζpos, hζle, hζlip, hζ0, hζT, hζone⟩ :=
    Energy.exists_smooth_timeCutoff_eq_one_on_Icc
      (show 0 < c - a by linarith) (show d - a < b - a by linarith)
  have hζ : MemLp ζ ∞ volume := hζsmooth.continuous.memLp_of_hasCompactSupport hζc
  let C := (4 / lam) * ((3 * (K : ℝ) / 2) * Ce + C0 + lam * L^2 * Ce + 2 / lam)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro v f ℓ β w hwmass hwderiv hpair hβ k h hh
  have hroomh := (Metric.cthickening_mono hh _).trans hroom
  have hχh := hχone.mono (Metric.cthickening_mono hh _)
  have he := nativeNirenberg_time_bound g α hO hOc hOs hη hηc hηb hχ k h hroomh
    hχh hab F hF hCF hlam (hηd k) (fun t ht x => hcoer t ht k h hh x)
    (herr k h hh) v f ℓ β w hwmass hwderiv hpair hβ ζ K
    (hζsmooth.of_le (by simp)) hζ (Eventually.of_forall hζpos) hζlip hζ0 hζT
  let energy := fun t => ∑ i, ∫ y, (η y * diffQuot k h (D i (v t)) y)^2
  have hEI : Integrable energy μ := integrable_finsetSum _ fun i _ =>
    integrable_integral_sq_cutoff_diffQuot_comp hO.measurableSet
      (hη.continuous.memLp_of_hasCompactSupport hηc) k h hroomh (D i) (Lp.memLp v)
  have hshift : MeasurePreserving (fun t : ℝ => t - a) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-a)
  have hζ' : MemLp (fun t => ζ (t - a)) ∞ μ :=
    (hζ.comp_measurePreserving hshift).restrict _
  have hζone' (t : ℝ) (ht : t ∈ Icc c d) : ζ (t - a) = 1 :=
    hζone (t - a) ⟨sub_le_sub_right ht.1 a, sub_le_sub_right ht.2 a⟩
  have hinner := Energy.integral_Icc_le_integral_mul_cutoff hEI
    (fun t => Finset.sum_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _)
    hζ' (fun t => hζpos (t - a)) hζone'
  have hU := (Lp.memLp v).norm.integrable_sq
  have hP := (Lp.memLp f).integrable_sq.integral_prod_left
  have hUle : (∫ t, ζ (t - a) * ‖v t‖^2 ∂μ) ≤ ∫ t, ‖v t‖^2 ∂μ := by
    apply integral_mono_ae (hU.mul_of_top_right hζ') hU
    exact Eventually.of_forall fun t => mul_le_of_le_one_left (sq_nonneg _) (hζle (t - a))
  have hPle : (∫ t, ζ (t - a) * (∫ y in O, f (t, y)^2) ∂μ) ≤
      ∫ t, (∫ y in O, f (t, y)^2) ∂μ := by
    apply integral_mono_ae (hP.mul_of_top_right hζ') hP
    exact Eventually.of_forall fun t => mul_le_of_le_one_left
      (integral_nonneg fun y => sq_nonneg _) (hζle (t - a))
  apply hinner.trans (he.trans _)
  dsimp only [C]
  conv_rhs => rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4 / lam)
  have hu := mul_le_mul_of_nonneg_left hUle
    (show 0 ≤ C0 + lam * L^2 * Ce by positivity)
  have hp := mul_le_mul_of_nonneg_left hPle (show 0 ≤ 2 / lam by positivity)
  have hUpos : 0 ≤ ∫ t, ‖v t‖^2 ∂μ := integral_nonneg fun t => sq_nonneg _
  have hPpos : 0 ≤ ∫ t, (∫ y in O, f (t, y)^2) ∂μ :=
    integral_nonneg fun t => integral_nonneg fun y => sq_nonneg _
  have hextra1 := mul_nonneg (show 0 ≤ 2 / lam by positivity) hUpos
  have hextra2 := mul_nonneg
    (show 0 ≤ (3 * (K : ℝ) / 2) * Ce + C0 + lam * L^2 * Ce by positivity) hPpos
  change _ ≤ ((3 * (K : ℝ) / 2) * Ce + C0 + lam * L^2 * Ce + 2 / lam) * _
  nlinarith only [hu, hp, hextra1, hextra2]

private lemma native_hessian_of_diffQuot_bound
    (g : SmoothRiemannianMetric I M) (α : M)
    {O O₀ : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {η : Eucl → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hO₀ : IsOpen O₀) (hηone : ∀ x ∈ O₀, η x = 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (v : Lp (TensorH1Compl g 0 0) 2 μ) {C δ : ℝ},
      0 < δ → Metric.cthickening δ (tsupport η) ⊆ O →
      let D := scalarChartPartial g α hO hOc hOs
      let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
      (∀ (k : Fin (Module.finrank ℝ E)) (h : ℝ), 0 < |h| → |h| ≤ δ →
        (∫ t, (∑ i, ∫ x, (η x * diffQuot k h (D i (v t)) x)^2) ∂μ) ≤ C) →
      ∃ H : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
          Lp ℝ 2 (μ.prod (volume.restrict O₀)),
        (∀ i k, ‖H i k‖ ≤ Real.sqrt C + L * ‖D i‖ * ‖v‖) ∧
        (∀ i k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
          (fun x => H i k (t, x)) (D i (v t)) O₀) ∧
        ∀ᵐ t ∂μ, Sobolev.Euclidean.MemWkp 2 2 (R (v t)) O₀ := by
  have hweaklim := exists_ae_hasWeakPartialDeriv_of_integral_sq_diffQuot_cutoff_le
    (μ := μ) hη hηc
  obtain ⟨L, hL, hlim⟩ := hweaklim
  refine ⟨L, hL, ?_⟩
  intro v C δ hδ hroom D R hbound
  have hsub : O₀ ⊆ O := by
    intro x hx
    apply hroom
    apply Metric.self_subset_cthickening
    exact subset_tsupport η (by change η x ≠ 0; rw [hηone x hx]; norm_num)
  let W := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    ((D i).compLpL 2 μ v)
  have hW (i) : ∀ᵐ t ∂μ, (fun x => W i (t, x)) =ᵐ[volume.restrict O] D i (v t) :=
    Lp.uncurry_compLpL_coeFn (𝕜 := ℝ) (by norm_num) (D i) v
  have hex (i k : Fin (Module.finrank ℝ E)) :
      ∃ H : Lp ℝ 2 (μ.prod (volume.restrict O₀)),
        ‖H‖ ≤ Real.sqrt C + L * ‖D i‖ * ‖v‖ ∧
        ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k (fun x => H (t, x)) (D i (v t)) O₀ := by
    have hnorm : ∀ h : ℝ, 0 < |h| → |h| ≤ δ →
        (∫ t, (∫ x, (η x * diffQuot k h (fun y => W i (t, y)) x)^2) ∂μ) ≤ C := by
      intro h hpos hh
      have hroomh := (Metric.cthickening_mono hh _).trans hroom
      have heq := integral_sq_cutoff_diffQuot_uncurry_compLpL
        hO.measurableSet (D i) v η k h hroomh
      change (∫ t, (∫ x, (η x * diffQuot k h
        (fun y => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          ((D i).compLpL 2 μ v) (t, y)) x)^2) ∂μ) ≤ C
      rw [heq]
      have hI (j) : Integrable
          (fun t => ∫ x, (η x * diffQuot k h (D j (v t)) x)^2) μ :=
        integrable_integral_sq_cutoff_diffQuot_comp hO.measurableSet
          (hη.continuous.memLp_of_hasCompactSupport hηc) k h hroomh (D j) (Lp.memLp v)
      apply le_trans _ (hbound k h hpos hh)
      apply integral_mono (hI i) (integrable_finsetSum _ fun j _ => hI j)
      intro t
      exact Finset.single_le_sum
        (f := fun j => ∫ x, (η x * diffQuot k h (D j (v t)) x)^2)
        (fun j _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ i)
    have hresult := hlim hO.measurableSet hO₀ hηone (Lp.memLp (W i)) k hδ hroom hnorm
    obtain ⟨H, hHnorm, hH⟩ := hresult
    refine ⟨H, hHnorm.trans ?_, ?_⟩
    · rw [← Lp.norm_def]
      have hn : ‖W i‖ ≤ ‖D i‖ * ‖v‖ := by
        change ‖Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          ((D i).compLpL 2 μ v)‖ ≤ _
        rw [LinearIsometry.norm_map]
        exact ((D i).compLpL 2 μ).le_of_opNorm_le (ContinuousLinearMap.norm_compLpL_le (D i)) v
      exact add_le_add_right
        ((mul_le_mul_of_nonneg_left hn hL).trans_eq (mul_assoc _ _ _).symm) _
    · filter_upwards [hH, hW i] with t ht hwt
      have hwt' := hwt.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
      exact ht.congr_ae hwt' Filter.EventuallyEq.rfl
  choose H hHnorm hH using hex
  refine ⟨H, hHnorm, hH, ?_⟩
  have hH' := ae_all_iff.mpr fun i => ae_all_iff.mpr (hH i)
  have hHLp := ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
    (Lp.memLp (H i k)).prodMk_left (by norm_num)
  filter_upwards [hH', hHLp] with t ht hmem
  apply Sobolev.Euclidean.memWkp_two_of_hasWeakPartialDeriv (by norm_num) hO₀
    ((Lp.memLp (R (v t))).mono_measure (Measure.restrict_mono hsub le_rfl))
    (g := fun i => D i (v t))
  · intro i
    exact ⟨(Lp.memLp (D i (v t))).mono_measure (Measure.restrict_mono hsub le_rfl),
      fun k => ⟨fun x => H i k (t, x), hmem i k, ht i k⟩⟩
  · intro i
    exact DeGiorgi.HasWeakPartialDeriv.restrict hO₀ hsub
      (scalarChartPartial_hasWeakPartialDeriv g α hO hOc hOs (v t) i)

omit [FiniteDimensional ℝ E] in
private lemma exists_continuous_coefficient_form
    {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    {O : Set Eucl} (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    (D : ι → X →L[ℝ] Lp ℝ 2 (volume.restrict O))
    {a b : ℝ} (A : ℝ → ι → ι → Eucl → ℝ)
    (hA : ∀ t i j, ContinuousOn (A t i j) (closure O))
    (hAc : ∀ i j, ContinuousOn (fun p : ℝ × Eucl => A p.1 i j p.2)
      (Icc a b ×ˢ closure O)) :
    (∀ i j, MemLp (fun p : ℝ × Eucl => A p.1 i j p.2) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O))) ∧
    ∃ F : ℝ → X →L[ℝ] X →L[ℝ] ℝ, ∃ CF : ℝ, 0 ≤ CF ∧
      (∀ t u v, F t u v = ∑ i, ∑ j, ∫ x in O, D i u x * A t i j x * D j v x) ∧
      (∀ u v, AEStronglyMeasurable (fun t => F t u v) (volume.restrict (Icc a b))) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ‖F t‖ ≤ CF := by
  classical
  let : IsFiniteMeasure (volume.restrict O) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hOc.measure_lt_top
  have hmem (t i j) : MemLp (A t i j) ∞ (volume.restrict O) :=
    (hA t i j).memLp_top_of_subset_isCompact hOc hO subset_closure
  have hprod (i j) : MemLp (fun p : ℝ × Eucl => A p.1 i j p.2) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)) := by
    have hm := (hAc i j).memLp_top_of_subset_isCompact (isCompact_Icc.prod hOc)
      (measurableSet_Icc.prod hO) (Set.prod_mono Subset.rfl subset_closure)
      (μ := (volume : Measure ℝ).prod volume)
    rwa [← Measure.prod_restrict] at hm
  have hcont : ContinuousOn (fun p : ℝ × Eucl => fun i j => A p.1 i j p.2)
      (Icc a b ×ˢ closure O) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hAc i j
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hOc).exists_bound_of_continuousOn hcont
  have hbound : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ i j, ∀ᵐ x ∂volume.restrict O, ‖A t i j x‖ ≤ |C| := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht i j
    filter_upwards [ae_restrict_mem hO] with x hx
    exact ((norm_le_pi_norm (fun j => A t i j x) j).trans
      (norm_le_pi_norm (fun i j => A t i j x) i)).trans
        ((hC (t, x) ⟨ht, subset_closure hx⟩).trans (le_abs_self C))
  have hfam := exists_bilinear_integral_weight_mul_family D A hmem
    (fun i j => (hprod i j).aestronglyMeasurable) (abs_nonneg C) hbound
  obtain ⟨F, hF, hFm, hFb⟩ := hfam
  exact ⟨hprod, F, ∑ i, ∑ j, |C| * ‖D i‖ * ‖D j‖, by positivity, hF, hFm, hFb⟩

private lemma exists_native_nirenberg_interior_form
    (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {a b c d : ℝ} (hab : a ≤ b) (hac : a < c) (hdb : d < b)
    (A : ℝ → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Eucl → ℝ)
    (hA : ∀ t i j, ContinuousOn (A t i j) (closure O))
    (hAd : ∀ t ∈ Icc a b, ∀ i j, DifferentiableOn ℝ (A t i j) O)
    (hAc : ∀ i j, ContinuousOn (fun p : ℝ × Eucl => A p.1 i j p.2)
      (Icc a b ×ˢ closure O))
    (hAD : ∀ i j, ContinuousOn (fun p : ℝ × Eucl => fderiv ℝ (A p.1 i j) p.2)
      (Icc a b ×ˢ O))
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ O) (hηb : ∀ x, |η x| ≤ 1) {lam : ℝ} (hlam : 0 < lam)
    (hcoer : ∀ t ∈ Icc a b, ∀ x ∈ O, ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
      lam * ∑ i, ξ i^2 ≤ ∑ i, ∑ j, A t i j x * ξ i * ξ j) :
    let μ := volume.restrict (Icc a b)
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let D := scalarChartPartial g α hO hOc hOs
    ∃ (χ : Eucl → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ),
      tsupport χ ⊆ O ∧
    ∃ F : ℝ → TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl g 0 0 →L[ℝ] ℝ,
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ Metric.cthickening δ (tsupport η) ⊆ O ∧
      (∀ i j, MemLp (fun p : ℝ × Eucl => χ p.2 * A p.1 i j p.2) ∞
        (μ.prod (volume.restrict O))) ∧
      (∀ t x y, F t x y = ∑ i, ∑ j, ∫ z in O, D i x z *
        (χ z * A t i j z) * D j y z) ∧
      ∀ (v : Lp (TensorH1Compl g 0 0) 2 μ)
        (f : Lp ℝ 2 (μ.prod (volume.restrict O)))
        (ℓ β : Lp (TensorH1Compl g 0 0 →L[ℝ] ℝ) 2 μ)
        (w : timeH1 (TensorH1Compl g 0 0 →L[ℝ] ℝ) (b - a)),
      (w.toFun =ᵐ[timeMeasure (b - a)] fun s => weightedChartMass R
        (hχ.continuous.memLp_of_hasCompactSupport hχc) (v (a + s))) →
      (w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s)) →
      (∀ z : Lp (TensorH1Compl g 0 0) 2 μ,
        (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) - ∫ t, F t (v t) (z t) ∂μ) →
      (∀ᵐ t ∂μ, ∀ x : TensorH1Compl g 0 0, β t x = ∫ y in O, f (t, y) * R x y) →
      ∀ (k : Fin (Module.finrank ℝ E)) (h : ℝ), |h| ≤ δ →
        (∫ t in Icc c d, (∑ i, ∫ y, (η y * diffQuot k h (D i (v t)) y)^2) ∂μ) ≤
          C * ((∫ t, ‖v t‖^2 ∂μ) + ∫ t, (∫ y in O, f (t, y)^2) ∂μ) := by
  intro μ R D
  have hcoercivity := nativeNirenberg_uniform_coercivity g α hO hOc hOs isCompact_Icc
    A (fun t _ => hA t) hAd
    (fun i j => (hAc i j).mono (Set.prod_mono Subset.rfl subset_closure)) hAD
    hη hηc hηs hηb hlam hcoer
  obtain ⟨δ₁, hδ₁, C0, hC0, hroom₁, hcoercivity⟩ := hcoercivity
  have herror := native_chart_error_bound_exists g α hO hOc hOs hηc hηs
  obtain ⟨δ₂, hδ₂, Ce, hCe, _, herror⟩ := herror
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hroom : Metric.cthickening δ (tsupport η) ⊆ O :=
    (Metric.cthickening_mono (min_le_left _ _) _).trans hroom₁
  obtain ⟨ε, χ, _, _, hχ, hχc, _, hχone, hχs⟩ :=
    Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      (hηc.cthickening (r := δ)) hO hroom
  have hχone' : EqOn χ (fun _ => 1) (Metric.cthickening δ (tsupport η)) :=
    fun x hx => hχone x (Metric.self_subset_cthickening _ hx)
  have hform := exists_continuous_coefficient_form hO.measurableSet hOc D
    (fun t i j x => χ x * A t i j x)
    (fun t i j => hχ.continuous.continuousOn.mul (hA t i j))
    (fun i j => (hχ.continuous.comp continuous_snd).continuousOn.mul (hAc i j))
  obtain ⟨hc, F, CF, _, hF, hFm, hFb⟩ := hform
  have hcoerF : ∀ t ∈ Icc a b, ∀ (k : Fin (Module.finrank ℝ E))
      (h : ℝ) (hh : |h| ≤ δ) (x : TensorH1Compl g 0 0),
      lam / 2 * (∑ i, ∫ y, (η y * diffQuot k h (D i x) y)^2) ≤
        -(F t x (nativeNirenbergCLM g α hO hOc hOs hη hηc k h
          ((Metric.cthickening_mono hh _).trans hroom) x)) + C0 * ‖x‖^2 := by
    intro t ht k h hh x
    rw [hF]
    rw [nativeNirenberg_cutoff_form g α hO hOc hOs hη hηc k h
      ((Metric.cthickening_mono hh _).trans hroom) x χ
      (fun y hy => hχone' ((Metric.cthickening_mono hh _) hy)) (A t)]
    exact hcoercivity t ht k h (hh.trans (min_le_left _ _)) x
  have hbound := nativeNirenberg_interior_time_bound g α hO hOc hOs hη hηc hηb
    (hχ.continuous.memLp_of_hasCompactSupport hχc) hroom hχone' hab hac hdb
    F hFm hFb hlam hC0 hCe hcoerF (fun k h hh => herror k h (hh.trans (min_le_right _ _)))
  obtain ⟨C, hC, hbound⟩ := hbound
  exact ⟨χ, hχ, hχc, hχs, F, δ, C, hδ, hC, hroom, hc, hF, hbound⟩

private lemma lp_linear_source_norm_le {Y ι : Type*} [MeasurableSpace Y] [Fintype ι]
    {ν : Measure Y} {c₀ : Y → ℝ} {c : ι → Y → ℝ}
    (hc₀ : MemLp c₀ ∞ ν) (hc : ∀ i, MemLp (c i) ∞ ν)
    (f : Lp ℝ 2 ν) (P : ι → Lp ℝ 2 ν)
    {B : Y → ℝ} (hB : MemLp B 2 ν)
    (heq : B =ᵐ[ν] fun y => c₀ y * f y - ∑ i, c i y * P i y) :
    ‖hB.toLp B‖ ≤ ‖scalarLpMultiplier hc₀‖ * ‖f‖ +
      ∑ i, ‖scalarLpMultiplier (hc i)‖ * ‖P i‖ := by
  classical
  let Z := scalarLpMultiplier hc₀ f - ∑ i, scalarLpMultiplier (hc i) (P i)
  have hZ : Z = hB.toLp B := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (scalarLpMultiplier hc₀ f)
        (∑ i, scalarLpMultiplier (hc i) (P i)),
      scalarLpMultiplier_coeFn hc₀ f,
      Lp.coeFn_finsetSum Finset.univ (fun i => scalarLpMultiplier (hc i) (P i)),
      ae_all_iff.mpr (fun i => scalarLpMultiplier_coeFn (hc i) (P i)),
      hB.coeFn_toLp, heq] with y hy h₀ hsum hcoeff hto hraw
    change (scalarLpMultiplier hc₀ f - ∑ i, scalarLpMultiplier (hc i) (P i)) y = _
    rw [hy, Pi.sub_apply, h₀, hsum, hto, hraw]
    simp only [Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hcoeff i
  rw [← hZ]
  exact (norm_sub_le _ _).trans (add_le_add ((scalarLpMultiplier hc₀).le_opNorm f)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (scalarLpMultiplier (hc i)).le_opNorm (P i))))

private lemma lp_linear_source_sq_bound {Y ι : Type*} [MeasurableSpace Y] [Fintype ι]
    {ν : Measure Y} {c₀ : Y → ℝ} {c : ι → Y → ℝ}
    (hc₀ : MemLp c₀ ∞ ν) (hc : ∀ i, MemLp (c i) ∞ ν)
    {Cp : ℝ} (hCp : 0 ≤ Cp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Lp ℝ 2 ν) (P : ι → Lp ℝ 2 ν)
      (B : Y → ℝ) (hB : MemLp B 2 ν) (vnorm : ℝ), 0 ≤ vnorm →
      (∀ i, ‖P i‖ ≤ Cp * vnorm) →
      (B =ᵐ[ν] fun y => c₀ y * f y - ∑ i, c i y * P i y) →
      ‖hB.toLp B‖^2 ≤ C * (vnorm^2 + ‖f‖^2) := by
  classical
  let A := ‖scalarLpMultiplier hc₀‖
  let G := (∑ i, ‖scalarLpMultiplier (hc i)‖) * Cp
  have hA : 0 ≤ A := norm_nonneg _
  have hG : 0 ≤ G := mul_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _) hCp
  have hC : 0 ≤ 2 * A^2 + 2 * G^2 :=
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg A))
      (mul_nonneg (by norm_num) (sq_nonneg G))
  refine ⟨2 * A^2 + 2 * G^2, hC, ?_⟩
  intro f P B hB vnorm hv hP hraw
  have hn := lp_linear_source_norm_le hc₀ hc f P hB hraw
  have hs : (∑ i, ‖scalarLpMultiplier (hc i)‖ * ‖P i‖) ≤ G * vnorm := by
    calc
      _ ≤ ∑ i, ‖scalarLpMultiplier (hc i)‖ * (Cp * vnorm) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hP i) (norm_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; exact (mul_assoc _ _ _).symm
  have hb : ‖hB.toLp B‖ ≤ A * ‖f‖ + G * vnorm := hn.trans (add_le_add_right hs _)
  have hsq := (sq_le_sq₀ (norm_nonneg _)
    (add_nonneg (mul_nonneg hA (norm_nonneg _)) (mul_nonneg hG hv))).mpr hb
  have hy := sq_nonneg (A * ‖f‖ - G * vnorm)
  have h1 := mul_nonneg (sq_nonneg A) (sq_nonneg vnorm)
  have h2 := mul_nonneg (sq_nonneg G) (sq_nonneg ‖f‖)
  nlinarith only [hsq, hy, h1, h2]

private lemma exists_flux_norm_bound {X Y Z ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Fintype ι] {μ : Measure Z} {ν : Measure Y} [SFinite ν]
    (D : ι → X →L[ℝ] Lp ℝ 2 ν) {A : ι → ι → Z × Y → ℝ}
    (hA : ∀ i j, MemLp (A i j) ∞ (μ.prod ν)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Lp X 2 μ) (P : ι → Lp ℝ 2 (μ.prod ν)),
      (∀ j, P j =ᵐ[μ.prod ν] fun p => ∑ i, A i j p *
        (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ((D i).compLpL 2 μ v)) p) →
      ∀ j, ‖P j‖ ≤ C * ‖v‖ := by
  classical
  let Cj := fun j => ∑ i, ‖scalarLpMultiplier (hA i j)‖ * ‖D i‖
  have hCj (j) : 0 ≤ Cj j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨∑ j, Cj j, Finset.sum_nonneg fun j _ => hCj j, ?_⟩
  intro v P hP j
  let U := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ((D i).compLpL 2 μ v)
  have hUnorm (i) : ‖U i‖ ≤ ‖D i‖ * ‖v‖ := by
    change ‖Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ((D i).compLpL 2 μ v)‖ ≤ _
    rw [LinearIsometry.norm_map]
    exact ((D i).compLpL 2 μ).le_of_opNorm_le (ContinuousLinearMap.norm_compLpL_le (D i)) v
  have heq : P j = ∑ i, scalarLpMultiplier (hA i j) (U i) := by
    apply Lp.ext
    filter_upwards [hP j,
      Lp.coeFn_finsetSum Finset.univ (fun i => scalarLpMultiplier (hA i j) (U i)),
      ae_all_iff.mpr (fun i => scalarLpMultiplier_coeFn (hA i j) (U i))]
      with p hp hsum hcoeff
    rw [hp, hsum]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (hcoeff i).symm
  rw [heq]
  calc
    _ ≤ ∑ i, ‖scalarLpMultiplier (hA i j) (U i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖scalarLpMultiplier (hA i j)‖ * (‖D i‖ * ‖v‖) :=
      Finset.sum_le_sum fun i _ => ((scalarLpMultiplier (hA i j)).le_opNorm (U i)).trans
        (mul_le_mul_of_nonneg_left (hUnorm i) (norm_nonneg _))
    _ = Cj j * ‖v‖ := by simp only [Cj, Finset.sum_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hCj j) (Finset.mem_univ j)) (norm_nonneg _)

private lemma lp_integral_norm_sq {Y Z : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup Y] {μ : Measure Z} (v : Lp Y 2 μ) :
    (∫ t, ‖v t‖^2 ∂μ) = ‖v‖^2 := by
  have h := (Lp.memLp v).eLpNorm_eq_integral_rpow_norm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hI : 0 ≤ ∫ t, ‖v t‖^2 ∂μ := integral_nonneg fun t => sq_nonneg _
  rw [Lp.norm_def, h]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hI]

omit [FiniteDimensional ℝ E] in
private lemma compact_product_memLp_top {a b : ℝ} {O : Set Eucl}
    (hO : MeasurableSet O) (hOc : IsCompact (closure O))
    {f : ℝ × Eucl → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ closure O)) :
    MemLp f ∞ ((volume.restrict (Icc a b)).prod (volume.restrict O)) := by
  have hm := hf.memLp_top_of_subset_isCompact (isCompact_Icc.prod hOc)
    (measurableSet_Icc.prod hO) (Set.prod_mono Subset.rfl subset_closure)
    (μ := (volume : Measure ℝ).prod volume)
  rwa [← Measure.prod_restrict] at hm

private lemma exists_native_normalized_mass_dual (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {χ : Eucl → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ O) {a b : ℝ} (hab : a < b)
    {S : Set (ℝ × Eucl)} (hS : IsOpen S) (hSsub : Icc a b ×ˢ closure O ⊆ S)
    {r : ℝ × Eucl → ℝ} (hr : ContDiffOn ℝ ∞ r S) (hrne : ∀ p ∈ S, r p ≠ 0)
    (v : Lp (TensorH1Compl g 0 0) 2 (volume.restrict (Icc a b)))
    (f : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (P : Fin (Module.finrank ℝ E) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O))) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict O)
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let D := scalarChartPartial g α hO hOc hOs
    let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 μ v)
    let Q := fun j p => (χ p.2 / r p) * P j p
    let B := fun p => χ p.2 * f p - ∑ j, P j p *
      fderiv ℝ (fun z => χ z.2 / r z) p (0, EuclideanSpace.single j 1)
    (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ O →
      (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν) =
        (∑ j, ∫ p, P j p * fderiv ℝ (fun z => φ z / r z) p
          (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, f p * φ p ∂ν) →
    (∀ j, MemLp (Q j) 2 ν) ∧ MemLp B 2 ν ∧
      ∃ ℓ : Lp (TensorH1Compl g 0 0 →L[ℝ] ℝ) 2 μ,
        ∃ w : timeH1 (TensorH1Compl g 0 0 →L[ℝ] ℝ) (b - a),
          (w.toFun =ᵐ[timeMeasure (b - a)] fun t => weightedChartMass R
            (hχ.continuous.memLp_of_hasCompactSupport hχc) (v (a + t))) ∧
          (w.deriv =ᵐ[timeMeasure (b - a)] fun t => ℓ (a + t)) ∧
          ∀ z : Lp (TensorH1Compl g 0 0) 2 μ,
            (∫ t, ℓ t (z t) ∂μ) =
              (∫ p, B p * (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
                (R.compLpL 2 μ z)) p ∂ν) -
              ∑ j, ∫ p, Q j p * (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
                ((D j).compLpL 2 μ z)) p ∂ν := by
  classical
  intro μ ν R D U Q B hfixed
  let : IsFiniteMeasure (volume.restrict O) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hOc.measure_lt_top
  have hcoef := normalized_cutoff_source_memLp (E := E) (a := a) (b := b) (O := O)
    (η := χ) (S := S) (r := r) hO hOc hχ hχc hS hSsub hr hrne U f P
  obtain ⟨_, hQ, _, herr⟩ := hcoef
  have hχp : MemLp (fun p : ℝ × Eucl => χ p.2) ∞ ν :=
    (hχ.continuous.memLp_top_of_hasCompactSupport hχc (volume.restrict O)).comp_snd μ
  have hB : MemLp B 2 ν := (hχp.fun_mul (r := 2) (Lp.memLp f)).sub
    (memLp_finsetSum Finset.univ fun j _ => herr j)
  have hdual := exists_chart_dual_raw R D hB hQ
  obtain ⟨ℓ, hℓ, hℓv⟩ := hdual
  let mass := weightedChartMass R (hχ.continuous.memLp_of_hasCompactSupport hχc)
  have htensor := native_cutoff_tensor_test g α hO hOc hOs hχ hχc hχs
    hS hSsub hr hrne U P (Lp.memLp f) hQ herr hfixed
  have htime := exists_timeH1_dual_of_tensor_integrals_on
    (ν := volume.restrict O) (X := TensorH1Compl g 0 0) (S := SmoothCcTensorH1 g 0 0)
    hab μ rfl (smoothToTensorH1Compl g 0 0) (denseRange_smoothToTensorH1Compl g 0 0)
    (mass.comp_memLp v) (Lp.memLp ℓ)
    (W := fun p => χ p.2 * U p) (B := B) (Q := Q)
    (R := fun s => R (smoothToTensorH1Compl g 0 0 s))
    (D := fun s j => D j (smoothToTensorH1Compl g 0 0 s))
    (fun τ s => weightedChartMass_tensor R
      (hχ.continuous.memLp_of_hasCompactSupport hχc) v τ (smoothToTensorH1Compl g 0 0 s))
    (fun τ s => hℓ τ (smoothToTensorH1Compl g 0 0 s)) htensor
  obtain ⟨w, hw, hdw⟩ := htime
  exact ⟨hQ, hB, ℓ, w, hw.symm, hdw, hℓv⟩

private lemma exists_native_normalized_diffQuot_bound
    (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {a b c d : ℝ} (hab : a < b) (hac : a < c) (hdb : d < b)
    (A : ℝ → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Eucl → ℝ)
    (hA : ∀ t i j, ContinuousOn (A t i j) (closure O))
    (hAd : ∀ t ∈ Icc a b, ∀ i j, DifferentiableOn ℝ (A t i j) O)
    (hAc : ∀ i j, ContinuousOn (fun p : ℝ × Eucl => A p.1 i j p.2)
      (Icc a b ×ˢ closure O))
    (hAD : ∀ i j, ContinuousOn (fun p : ℝ × Eucl => fderiv ℝ (A p.1 i j) p.2)
      (Icc a b ×ˢ O))
    {S : Set (ℝ × Eucl)} (hS : IsOpen S) (hSsub : Icc a b ×ˢ closure O ⊆ S)
    {r : ℝ × Eucl → ℝ} (hr : ContDiffOn ℝ ∞ r S) (hrne : ∀ p ∈ S, r p ≠ 0)
    {η : Eucl → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ O) (hηb : ∀ x, |η x| ≤ 1) {lam : ℝ} (hlam : 0 < lam)
    (hcoer : ∀ t ∈ Icc a b, ∀ x ∈ O, ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
      lam * ∑ i, ξ i^2 ≤ ∑ i, ∑ j, A t i j x * ξ i * ξ j) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict O)
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let D := scalarChartPartial g α hO hOc hOs
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ Metric.cthickening δ (tsupport η) ⊆ O ∧
      ∀ (v : Lp (TensorH1Compl g 0 0) 2 μ) (f : Lp ℝ 2 ν)
        (P : Fin (Module.finrank ℝ E) → Lp ℝ 2 ν),
      let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 μ v)
      let DU := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        ((D i).compLpL 2 μ v)
      (∀ j, P j =ᵐ[ν] fun p => ∑ i, (r p * A p.1 i j p.2) * DU i p) →
      (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ O →
        (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ j, ∫ p, P j p * fderiv ℝ (fun z => φ z / r z) p
            (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, f p * φ p ∂ν) →
      ∀ (k : Fin (Module.finrank ℝ E)) (h : ℝ), |h| ≤ δ →
        (∫ t in Icc c d, (∑ i, ∫ y, (η y * diffQuot k h (D i (v t)) y)^2) ∂μ) ≤
          C * (‖v‖^2 + ‖f‖^2) := by
  intro μ ν R D
  have hsetup := exists_native_nirenberg_interior_form g α hO hOc hOs hab.le hac hdb
    A hA hAd hAc hAD hη hηc hηs hηb hlam hcoer
  obtain ⟨χ, hχ, hχc, hχs, Form, δ, Ct, hδ, hCt, hroom, hcoef, hForm, htime⟩ := hsetup
  have hχprod : MemLp (fun p : ℝ × Eucl => χ p.2) ∞ ν :=
    (hχ.continuous.memLp_top_of_hasCompactSupport hχc (volume.restrict O)).comp_snd μ
  have hχr : ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => χ p.2 / r p) S :=
    (hχ.comp contDiff_snd).contDiffOn.div hr hrne
  let e := fun j p => fderiv ℝ (fun z : ℝ × Eucl => χ z.2 / r z) p
    (0, EuclideanSpace.single j 1)
  have he (j : Fin (Module.finrank ℝ E)) : MemLp (e j) ∞ ν :=
    compact_product_memLp_top hO.measurableSet hOc
      ((((hχr.fderiv_of_isOpen hS (m := ∞) (by simp)).clm_apply
        contDiffOn_const).continuousOn).mono hSsub)
  have hweighted (i j) : MemLp (fun p : ℝ × Eucl => r p * A p.1 i j p.2) ∞ ν :=
    compact_product_memLp_top hO.measurableSet hOc ((hr.continuousOn.mono hSsub).mul (hAc i j))
  have hfluxbound := exists_flux_norm_bound D hweighted
  obtain ⟨Cp, hCp, hfluxbound⟩ := hfluxbound
  have hsourcebound := lp_linear_source_sq_bound hχprod he hCp
  obtain ⟨Cb, hCb, hsourcebound⟩ := hsourcebound
  refine ⟨δ, Ct * (1 + Cb), hδ, mul_nonneg hCt (by positivity), hroom, ?_⟩
  intro v f P U DU hP hweak k h hh
  have hmass := exists_native_normalized_mass_dual g α hO hOc hOs
    hχ hχc hχs hab hS hSsub hr hrne v f P hweak
  obtain ⟨hQ, hB, ℓ, w, hw, hdw, hℓ⟩ := hmass
  let B := fun p => χ p.2 * f p - ∑ j, P j p * e j p
  let Q := fun j p => (χ p.2 / r p) * P j p
  have hmem : ∀ᵐ p ∂ν, p.1 ∈ Icc a b ∧ p.2 ∈ O := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod hO.measurableSet)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    exact ⟨ht, hx⟩
  have hQeq (j) : Q j =ᵐ[ν] fun p => ∑ i, (χ p.2 * A p.1 i j p.2) * DU i p := by
    filter_upwards [hP j, hmem] with p hp hpm
    have hrp := hrne p (hSsub ⟨hpm.1, subset_closure hpm.2⟩)
    change (χ p.2 / r p) * P j p = _
    rw [hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  have hsplit := source_flux_split R D (fun i j p => χ p.2 * A p.1 i j p.2)
    hcoef Form hForm v ℓ B Q hB hQeq hℓ
  obtain ⟨β, hβ, hpair⟩ := hsplit
  let fB := hB.toLp B
  have hb : ‖fB‖^2 ≤ Cb * (‖v‖^2 + ‖f‖^2) := by
    apply hsourcebound f P B hB ‖v‖ (norm_nonneg _) (hfluxbound v P hP)
    exact Eventually.of_forall fun p => congrArg (fun y : ℝ => χ p.2 * f p - y)
      (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  have hβ' : ∀ᵐ t ∂μ, ∀ x : TensorH1Compl g 0 0,
      β t x = ∫ y in O, fB (t, y) * R x y := by
    filter_upwards [hβ, Measure.ae_ae_of_ae_prod hB.coeFn_toLp] with t ht hft x
    rw [ht]
    apply integral_congr_ae
    filter_upwards [hft] with y hy
    exact congrArg (fun z : ℝ => z * R x y) hy.symm
  have henergy := htime v fB ℓ β w hw hdw hpair hβ' k h hh
  have hfBint : (∫ t, (∫ y in O, fB (t, y)^2) ∂μ) = ‖fB‖^2 := by
    rw [← integral_prod _ (Lp.memLp fB).integrable_sq]
    simpa only [Real.norm_eq_abs, sq_abs] using lp_integral_norm_sq fB
  have hnorm := lp_integral_norm_sq v
  apply henergy.trans
  rw [hnorm, hfBint]
  have hm := mul_le_mul_of_nonneg_left hb hCt
  have hz := mul_nonneg hCt (sq_nonneg ‖f‖)
  nlinarith only [hm, hz]

private lemma native_hessian_of_restricted_diffQuot_bound
    (g : SmoothRiemannianMetric I M) (α : M)
    {O O₀ : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {μ : Measure ℝ} (S : Set ℝ) [IsLocallyFiniteMeasure (μ.restrict S)]
    {η : Eucl → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hO₀ : IsOpen O₀) (hηone : ∀ x ∈ O₀, η x = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : Lp (TensorH1Compl g 0 0) 2 μ) {C δ : ℝ},
      0 ≤ C → 0 < δ → Metric.cthickening δ (tsupport η) ⊆ O →
      let D := scalarChartPartial g α hO hOc hOs
      let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
      (∀ (k : Fin (Module.finrank ℝ E)) (h : ℝ), 0 < |h| → |h| ≤ δ →
        (∫ t in S, (∑ i, ∫ x, (η x * diffQuot k h (D i (v t)) x)^2) ∂μ) ≤ C) →
      ∃ H : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
          Lp ℝ 2 ((μ.restrict S).prod (volume.restrict O₀)),
        (∑ i, ∑ j, ‖H i j‖^2) ≤ K * (C + ‖v‖^2) ∧
        (∀ i k, ∀ᵐ t ∂μ.restrict S, DeGiorgi.HasWeakPartialDeriv k
          (fun x => H i k (t, x)) (D i (v t)) O₀) ∧
        ∀ᵐ t ∂μ.restrict S, Sobolev.Euclidean.MemWkp 2 2 (R (v t)) O₀ := by
  have hHessian := native_hessian_of_diffQuot_bound g α hO hOc hOs
    (μ := μ.restrict S) hη hηc hO₀ hηone
  obtain ⟨L, hL, hHessian⟩ := hHessian
  let D := scalarChartPartial g α hO hOc hOs
  let K := ∑ i : Fin (Module.finrank ℝ E), ∑ _j : Fin (Module.finrank ℝ E),
    (2 + 2 * L^2 * ‖D i‖^2)
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg L)) (sq_nonneg _))
  refine ⟨K, hK, ?_⟩
  intro v C δ hC hδ hroom D' R hbound
  have hvS : MemLp (v : ℝ → TensorH1Compl g 0 0) 2 (μ.restrict S) :=
    (Lp.memLp v).mono_measure Measure.restrict_le_self
  let vS := hvS.toLp v
  have hvSeq : (vS : ℝ → TensorH1Compl g 0 0) =ᵐ[μ.restrict S] v := hvS.coeFn_toLp
  have hvSnorm : ‖vS‖ ≤ ‖v‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hboundS : ∀ (k : Fin (Module.finrank ℝ E)) (h : ℝ), 0 < |h| → |h| ≤ δ →
      (∫ t, (∑ i, ∫ x, (η x * diffQuot k h (D i (vS t)) x)^2) ∂μ.restrict S) ≤ C := by
    intro k h hpos hh
    apply le_trans _ (hbound k h hpos hh)
    apply le_of_eq
    apply integral_congr_ae
    exact hvSeq.mono fun t ht => congrArg
      (fun z : TensorH1Compl g 0 0 =>
        ∑ i, ∫ x, (η x * diffQuot k h (D i z) x)^2) ht
  have hresult := hHessian vS hδ hroom hboundS
  obtain ⟨H, hHnorm, hHweak, hW⟩ := hresult
  refine ⟨H, ?_, ?_, ?_⟩
  · have hnorm (i j : Fin (Module.finrank ℝ E)) :
        ‖H i j‖ ≤ Real.sqrt C + L * ‖D i‖ * ‖v‖ :=
      (hHnorm i j).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left hvSnorm (mul_nonneg hL (norm_nonneg _))) _)
    have hsq (i j : Fin (Module.finrank ℝ E)) :
        ‖H i j‖^2 ≤ (2 + 2 * L^2 * ‖D i‖^2) * (C + ‖v‖^2) := by
      have h := (sq_le_sq₀ (norm_nonneg _)
        (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg
          (mul_nonneg hL (norm_nonneg _)) (norm_nonneg _)))).mpr (hnorm i j)
      have hroot := Real.sq_sqrt hC
      have hy := sq_nonneg (Real.sqrt C - L * ‖D i‖ * ‖v‖)
      have hx := mul_nonneg (mul_nonneg (sq_nonneg L) (sq_nonneg ‖D i‖)) hC
      nlinarith only [h, hroot, hy, hx, sq_nonneg ‖v‖]
    calc
      _ ≤ ∑ i, ∑ j : Fin (Module.finrank ℝ E),
          (2 + 2 * L^2 * ‖D i‖^2) * (C + ‖v‖^2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsq i j
      _ = _ := by simp only [K, Finset.sum_mul]
  · intro i j
    filter_upwards [hHweak i j, hvSeq] with t ht hvt
    simpa only [hvt] using ht
  · filter_upwards [hW, hvSeq] with t ht hvt
    simpa only [hvt] using ht

private lemma exists_native_normalized_hessian
    (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {a b c d : ℝ} (hab : a < b) (hac : a < c) (hdb : d < b)
    (A : ℝ → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Eucl → ℝ)
    (hA : ∀ t i j, ContinuousOn (A t i j) (closure O))
    (hAd : ∀ t ∈ Icc a b, ∀ i j, DifferentiableOn ℝ (A t i j) O)
    (hAc : ∀ i j, ContinuousOn (fun p : ℝ × Eucl => A p.1 i j p.2)
      (Icc a b ×ˢ closure O))
    (hAD : ∀ i j, ContinuousOn (fun p : ℝ × Eucl => fderiv ℝ (A p.1 i j) p.2)
      (Icc a b ×ˢ O))
    {S : Set (ℝ × Eucl)} (hS : IsOpen S) (hSsub : Icc a b ×ˢ closure O ⊆ S)
    {r : ℝ × Eucl → ℝ} (hr : ContDiffOn ℝ ∞ r S) (hrne : ∀ p ∈ S, r p ≠ 0)
    {O₀ : Set Eucl} (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O)
    {lam : ℝ} (hlam : 0 < lam)
    (hcoer : ∀ t ∈ Icc a b, ∀ x ∈ O, ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
      lam * ∑ i, ξ i^2 ≤ ∑ i, ∑ j, A t i j x * ξ i * ξ j) :
    let μ := volume.restrict (Icc a b)
    let ν := μ.prod (volume.restrict O)
    let R := (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 g)
    let D := scalarChartPartial g α hO hOc hOs
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : Lp (TensorH1Compl g 0 0) 2 μ) (f : Lp ℝ 2 ν)
        (P : Fin (Module.finrank ℝ E) → Lp ℝ 2 ν),
      let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 μ v)
      let DU := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        ((D i).compLpL 2 μ v)
      (∀ j, P j =ᵐ[ν] fun p => ∑ i, (r p * A p.1 i j p.2) * DU i p) →
      (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ O →
        (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ j, ∫ p, P j p * fderiv ℝ (fun z => φ z / r z) p
            (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, f p * φ p ∂ν) →
      ∃ H : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
          Lp ℝ 2 ((volume.restrict (Icc c d)).prod (volume.restrict O₀)),
        (∑ i, ∑ j, ‖H i j‖^2) ≤ C * (‖v‖^2 + ‖f‖^2) ∧
        (∀ i k, ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv k
          (fun x => H i k (t, x)) (D i (v t)) O₀) ∧
        ∀ᵐ t ∂volume.restrict (Icc c d), Sobolev.Euclidean.MemWkp 2 2 (R (v t)) O₀ := by
  intro μ ν R D
  have hO₀c : IsCompact (closure O₀) :=
    hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)
  have hcutoff := Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood hO₀c hO hO₀O
  obtain ⟨ε, η, _hε, _, hη, hηc, hηrange, hηone, hηs⟩ := hcutoff
  have hηb (x) : |η x| ≤ 1 := by
    have hx := hηrange (mem_range_self x)
    exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hdiff := exists_native_normalized_diffQuot_bound g α hO hOc hOs hab hac hdb
    A hA hAd hAc hAD hS hSsub hr hrne hη hηc hηs hηb hlam hcoer
  obtain ⟨δ, Ct, hδ, hCt, hroom, hdiff⟩ := hdiff
  have hess := native_hessian_of_restricted_diffQuot_bound g α hO hOc hOs
    (μ := μ) (Icc c d) (hη.of_le (by simp)) hηc hO₀
    (fun x hx => hηone x (Metric.self_subset_cthickening (closure O₀) (subset_closure hx)))
  obtain ⟨KH, hKH, hess⟩ := hess
  refine ⟨KH * (Ct + 1), mul_nonneg hKH (add_nonneg hCt zero_le_one), ?_⟩
  intro v f P U DU hP hweak
  have hresult := hess v (mul_nonneg hCt
    (add_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖f‖)))
    hδ hroom (fun k h _ hh => hdiff v f P hP hweak k h hh)
  obtain ⟨H, hHnorm, hHweak, hW⟩ := hresult
  have hnorm : (∑ i, ∑ j, ‖H i j‖^2) ≤ KH * (Ct + 1) * (‖v‖^2 + ‖f‖^2) := by
    have hx := mul_nonneg hKH (sq_nonneg ‖f‖)
    nlinarith only [hHnorm, hx]
  have hmeq : μ.restrict (Icc c d) = volume.restrict (Icc c d) :=
    Measure.restrict_restrict_of_subset (Icc_subset_Icc hac.le hdb.le)
  have hfinal : ∃ H : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Lp ℝ 2 ((μ.restrict (Icc c d)).prod (volume.restrict O₀)),
      (∑ i, ∑ j, ‖H i j‖^2) ≤ KH * (Ct + 1) * (‖v‖^2 + ‖f‖^2) ∧
      (∀ i k, ∀ᵐ t ∂μ.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv k
        (fun x => H i k (t, x)) (D i (v t)) O₀) ∧
      ∀ᵐ t ∂μ.restrict (Icc c d), Sobolev.Euclidean.MemWkp 2 2 (R (v t)) O₀ :=
    ⟨H, hnorm, hHweak, hW⟩
  have heq := congrArg (fun ν' : Measure ℝ =>
    ∃ H : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Lp ℝ 2 (ν'.prod (volume.restrict O₀)),
      (∑ i, ∑ j, ‖H i j‖^2) ≤ KH * (Ct + 1) * (‖v‖^2 + ‖f‖^2) ∧
      (∀ i k, ∀ᵐ t ∂ν', DeGiorgi.HasWeakPartialDeriv k
        (fun x => H i k (t, x)) (D i (v t)) O₀) ∧
      ∀ᵐ t ∂ν', Sobolev.Euclidean.MemWkp 2 2 (R (v t)) O₀) hmeq
  exact heq.mp hfinal


open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

private def nativeMetricFamily (D : RealTimeInterval)
    (g : ℝ → SmoothRiemannianMetric I M) : MetricConnectionFamilyOn (I := I) (M := M) D where
  metric := g
  connection t := leviCivitaConnectionOfMetric (g t)
  metricCompatible t := leviCivitaConnectionOfMetric_isMetricCompatible (g t)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_invGram_coercivity {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {a b : ℝ} (hKD : Icc a b ⊆ D.regular) (α : M)
    {O : Set Eucl} (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ t ∈ Icc a b, ∀ x ∈ O,
      ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
      lam * ∑ i, ξ i^2 ≤ ∑ i, ∑ j, invGramOnEuclid (g t) α i j x * ξ i * ξ j := by
  obtain ⟨lam, hlam, hcoer⟩ := exists_uniform_inv_gram_quadratic_lower_bound
    (G := nativeMetricFamily D g) hg isCompact_Icc hKD α hOc hOs
  refine ⟨lam, hlam, ?_⟩
  intro t ht x hx ξ
  have hb := hcoer t ht x (subset_closure hx) (WithLp.toLp 2 ξ)
  have hn : ‖(WithLp.toLp 2 ξ : Eucl)‖^2 = ∑ i, ξ i^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    change ‖ξ i‖^2 = (ξ i)^2
    simp only [Real.norm_eq_abs, sq_abs]
  have he : ⟪(WithLp.toLp 2 ξ : Eucl), DeGiorgi.matMulE
      (Matrix.of fun i j => invGramOnEuclid (g t) α i j x) (WithLp.toLp 2 ξ)⟫_ℝ =
      ∑ i, ∑ j, invGramOnEuclid (g t) α i j x * ξ i * ξ j := by
    change (DeGiorgi.matMulE _ _).ofLp ⬝ᵥ star (WithLp.toLp 2 ξ).ofLp = _
    rw [DeGiorgi.matMulE_ofLp, dotProduct_comm]
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, Matrix.of_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change ξ i * (invGramOnEuclid (g t) α i j x * ξ j) = _
    ring
  change lam * ‖(WithLp.toLp 2 ξ : Eucl)‖^2 ≤
    ⟪(WithLp.toLp 2 ξ : Eucl), DeGiorgi.matMulE
      (Matrix.of fun i j => invGramOnEuclid (g t) α i j x) (WithLp.toLp 2 ξ)⟫_ℝ at hb
  rwa [hn, he] at hb

omit [T2Space M] [SigmaCompactSpace M] in
private lemma metric_nirenberg_coefficients {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {a b : ℝ} (hKD : Icc a b ⊆ D.regular) (α : M)
    {O : Set Eucl} (hO : IsOpen O)
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    (∀ t i j, ContinuousOn (invGramOnEuclid (g t) α i j) (closure O)) ∧
    (∀ t ∈ Icc a b, ∀ i j, DifferentiableOn ℝ (invGramOnEuclid (g t) α i j) O) ∧
    (∀ i j, ContinuousOn (fun p : ℝ × Eucl => invGramOnEuclid (g p.1) α i j p.2)
      (Icc a b ×ˢ closure O)) ∧
    (∀ i j, ContinuousOn (fun p : ℝ × Eucl =>
      fderiv ℝ (invGramOnEuclid (g p.1) α i j) p.2) (Icc a b ×ˢ O)) := by
  have htarget : O ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target := by
    simpa only [Chart.chartTargetEuclid,
      (isOpen_extChartAt_target (I := I) α).interior_eq] using subset_closure.trans hOs
  refine ⟨fun t i j => (invGramOnEuclid_contDiffOn (g t) α i j).continuousOn.mono hOs,
    fun t _ i j => ((invGramOnEuclid_contDiffOn (g t) α i j).mono
      (subset_closure.trans hOs)).differentiableOn (by simp), ?_, ?_⟩
  · intro i j
    exact (invGramOnEuclid_family_continuousOn
      (G := nativeMetricFamily D g) hg hKD α i j).mono (prod_mono Subset.rfl hOs)
  · intro i j
    exact (invGramOnEuclid_family_fderiv_contDiffOn
      (G := nativeMetricFamily D g) hg hKD α hO htarget i j).continuousOn

omit [T2Space M] [SigmaCompactSpace M] in
private lemma metric_density_smooth_nonzero {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g) (α : M) :
    IsOpen (D.regular ×ˢ Chart.chartTargetEuclid (I := I) α) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2)
      (D.regular ×ˢ Chart.chartTargetEuclid (I := I) α) ∧
    ∀ p ∈ D.regular ×ˢ Chart.chartTargetEuclid (I := I) α,
      densityOnEuclid (g p.1) α p.2 ≠ 0 := by
  refine ⟨D.regular_isOpen.prod (chartTargetEuclid_isOpen α),
    densityOnEuclid_family_contDiffOn (G := nativeMetricFamily D g) hg Subset.rfl α, ?_⟩
  intro p hp
  exact (densityOnEuclid_pos (g p.1) α hp.2).ne'


private lemma normalize_ricci_chart_identity
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y}
    [IsLocallyFiniteMeasure μ] {S : Set Y} (hS : IsOpen S) {ρ u f R : Y → ℝ} (v : Y)
    (hu : MemLp u 2 μ) (hweighted : MemLp (fun x => ρ x * (f x - R x * u x)) 2 μ)
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ S) (hρne : ∀ x ∈ S, ρ x ≠ 0)
    (hρneAE : ∀ᵐ x ∂μ, ρ x ≠ 0)
    (hρt : ∀ᵐ x ∂μ, fderiv ℝ ρ x v = -R x * ρ x)
    (L : (Y → ℝ) → ℝ)
    (hweak : ∀ φ : Y → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ S → (∫ x, ρ x * u x * fderiv ℝ φ x v ∂μ) =
        L φ - ∫ x, ρ x * (f x - R x * u x) * φ x ∂μ)
    {φ : Y → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ S) :
    (∫ x, u x * fderiv ℝ φ x v ∂μ) =
      L (fun x => φ x / ρ x) - ∫ x, f x * φ x ∂μ := by
  have hn := integral_fderiv_eq_of_weighted_identity hS v
    (hu.locallyIntegrable (by norm_num)) (hweighted.locallyIntegrable (by norm_num))
    hρ hρne L hweak hφ hφc hφs
  apply hn.trans
  congr 1
  apply integral_congr_ae
  filter_upwards [hρneAE, hρt] with x hne ht
  rw [ht]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
private lemma product_spatial_fderiv {φ : ℝ × Eucl → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (t : ℝ) (x y : Eucl) :
    fderiv ℝ (fun z => φ (t, z)) x y = fderiv ℝ φ (t, x) (0, y) := by
  have hinner : HasFDerivAt (fun z : Eucl => (t, z))
      ((0 : Eucl →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Eucl)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hcomp := ((hφ.differentiable (by simp) (t, x)).hasFDerivAt.comp x hinner).fderiv
  exact congrArg (fun L : Eucl →L[ℝ] ℝ => L y) hcomp

private lemma coefficient_flux_exists {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {ι : Type*} [Fintype ι]
    (A : ι → ι → Y → ℝ) (hA : ∀ i j, MemLp (A i j) ∞ μ)
    (V : ι → Lp ℝ 2 μ) :
    ∃ P : ι → Lp ℝ 2 μ, ∀ j, P j =ᵐ[μ] fun x => ∑ i, A i j x * V i x := by
  have hmem (j) : MemLp (fun x => ∑ i, A i j x * V i x) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ => (hA i j).fun_mul (r := 2) (Lp.memLp _)
  exact ⟨fun j => (hmem j).toLp _, fun j => (hmem j).coeFn_toLp⟩

omit [FiniteDimensional ℝ E] in
private lemma coefficient_flux_integral {μ : Measure (ℝ × Eucl)}
    [IsLocallyFiniteMeasure μ]
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (hA : ∀ i j, MemLp (A i j) ∞ μ)
    (V P : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ)
    (hP : ∀ j, P j =ᵐ[μ] fun p => ∑ i, A i j p * V i p)
    {φ : ℝ × Eucl → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∑ j, ∫ p, P j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) =
      ∫ p, ∑ i, ∑ j, A i j p * V i p *
        fderiv ℝ (fun y => φ (p.1, y)) p.2 (EuclideanSpace.single j 1) ∂μ := by
  have hint (i j : Fin (Module.finrank ℝ E)) : Integrable (fun p =>
      A i j p * V i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)) μ :=
    ((hA i j).fun_mul (r := 2) (Lp.memLp _)).locallyIntegrable (by norm_num)
      |>.integrable_smul_right_of_hasCompactSupport
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hφc.fderiv_apply (𝕜 := ℝ) (0, EuclideanSpace.single j 1))
  calc
    _ = ∑ j, ∫ p, ∑ i, A i j p * V i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ := by
      apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      filter_upwards [hP j] with p hp
      rw [hp, Finset.sum_mul]
    _ = ∑ j, ∑ i, ∫ p, A i j p * V i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ := by
      apply Finset.sum_congr rfl
      intro j _
      exact integral_finsetSum _ (fun i _ => hint i j)
    _ = ∑ i, ∑ j, ∫ p, A i j p * V i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ := Finset.sum_comm
    _ = ∫ p, ∑ i, ∑ j, A i j p * V i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_finsetSum _ (fun j _ => hint i j)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => congrArg
          (fun z : ℝ => A i j p * V i p * z)
          (product_spatial_fderiv hφ p.1 p.2 (EuclideanSpace.single j 1)).symm


omit [SigmaCompactSpace M] in
private lemma metric_density_time_fderiv {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {t : ℝ} (ht : t ∈ D.regular)
    (hpde : ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {x : Eucl} (hx : x ∈ Chart.chartTargetEuclid (I := I) α) :
    fderiv ℝ (fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2) (t, x) (1, 0) =
      -metricScalarAt (g t) ((extChartAt I α).symm ((toEuclidean (E := E)).symm x)) *
        densityOnEuclid (g t) α x := by
  have hx' : x ∈ toEuclidean (E := E) '' interior (extChartAt I α).target := by
    simpa only [Chart.chartTargetEuclid,
      (isOpen_extChartAt_target (I := I) α).interior_eq] using hx
  have htder := densityOnEuclid_family_fderiv_time_eq
    (G := nativeMetricFamily D g) hg ht α hx'
  change fderiv ℝ (fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2) (t, x) (1, 0) =
    (1 / 2) * traceTimeDerivMetric (I := I) g t
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm x)) *
      densityOnEuclid (g t) α x at htder
  rw [PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hpde] at htder
  exact htder.trans (by ring)

open DifferentialGeometry.CheegerGromovCompactness

private lemma actual_metric_chart_hessian
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {c d : ℝ} (hlc : lo < c) (_hcd : c < d) (hdh : d < hi)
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
  ∃ N : ℝ, 0 ≤ N ∧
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
      ∃ Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 ν₀,
        ((∑ i, ∑ j, ‖Hess i j‖^2) ≤ N * (‖V‖^2 + ‖F‖^2)) ∧
        (∀ i j, ∀ᵐ t ∂volume.restrict (Icc c d),
          DeGiorgi.HasWeakPartialDeriv j
            (fun y => Hess i j (t, y)) (fun y => DU i (t, y)) O₀) ∧
        (∀ᵐ t ∂volume.restrict (Icc c d), MemWkp 2 2 (fun y => U (t, y)) O₀) ∧
        ∃ P : Fin (Module.finrank ℝ E) → Lp ℝ 2 μProd,
          (∀ j, P j =ᵐ[μProd] fun p => ∑ i, A p.1 i j p.2 * DU i p) ∧
          ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo lo hi ×ˢ O →
            (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μProd) =
              (∑ j, ∫ p, P j p * fderiv ℝ (fun z => φ z / ρ z.1 z.2) p
                (0, EuclideanSpace.single j 1) ∂μProd) - ∫ p, Hsrc p * φ p ∂μProd := by
  intro μ₀ L X K ν μO μProd ν₀ pt μ e R Q ρ A
  have hlocal := scalarWeakBoundaryChartEquation g₀ hg hlt hKD hb hpde α hO hOc hOs
  obtain ⟨hρ, hA, _hρt, Nold, hNold, _hρN, _hAl, _hAu, hdata⟩ := hlocal
  have hcoeff := metric_nirenberg_coefficients hg hKD α hO hOs
  obtain ⟨hAi, hAd, hAc, hAD⟩ := hcoeff
  have hcoefficient := metric_invGram_coercivity hg hKD α hOc hOs
  obtain ⟨lam, hlam, hcoer⟩ := hcoefficient
  have hrd := metric_density_smooth_nonzero hg α
  obtain ⟨hS, hr, hrne⟩ := hrd
  have hbound := exists_native_normalized_hessian g₀ α hO hOc hOs hlt hlc hdh
    (fun t i j => invGramOnEuclid (g t) α i j) hAi hAd hAc hAD
    hS (prod_mono hKD hOs) hr hrne hO₀ hO₀O hlam hcoer
  obtain ⟨Ch, hCh, hbound⟩ := hbound
  refine ⟨Ch * (1 + Nold), mul_nonneg hCh (by linarith only [hNold]), ?_⟩
  intro f₀ F V hw U DU Hsrc
  have hd := hdata f₀ F V hw
  obtain ⟨hnorm, _hRf, _hU, _hH, hDU, _hpartial, hweighted, hweak⟩ := hd
  let Sc := fun p : ℝ × Eucl => metricScalarAt (g p.1)
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm p.2))
  have hcoef (i j : Fin (Module.finrank ℝ E)) :
      MemLp (fun p : ℝ × Eucl => A p.1 i j p.2) ∞ μProd :=
    compact_product_memLp_top hO.measurableSet hOc
      (((weightedInvGramOnEuclid_family_contDiffOn (G := nativeMetricFamily D g)
        hg hKD α (show closure O ⊆ toEuclidean (E := E) '' interior
          (extChartAt I α).target by
            simpa only [Chart.chartTargetEuclid,
              (isOpen_extChartAt_target (I := I) α).interior_eq] using hOs) i j)).continuousOn)
  have hflux_exists := coefficient_flux_exists (Y := ℝ × Eucl) (μ := μProd)
    (ι := Fin (Module.finrank ℝ E)) (fun i j p => A p.1 i j p.2) hcoef DU
  obtain ⟨P, hP⟩ := hflux_exists
  have hmem : ∀ᵐ p ∂μProd, p.1 ∈ K ∧ p.2 ∈ O := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod hO.measurableSet)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    exact ⟨ht, hy⟩
  have hρneAE : ∀ᵐ p ∂μProd, ρ p.1 p.2 ≠ 0 :=
    hmem.mono fun p hp => (densityOnEuclid_pos (g p.1) α (hOs (subset_closure hp.2))).ne'
  have hρtAE : ∀ᵐ p ∂μProd,
      fderiv ℝ (fun q : ℝ × Eucl => ρ q.1 q.2) p (1, 0) = -Sc p * ρ p.1 p.2 :=
    hmem.mono fun p hp => metric_density_time_fderiv hg (hKD hp.1) (hpde p.1 hp.1)
      α (hOs (subset_closure hp.2))
  have hρsmooth : ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => ρ p.1 p.2) (Ioo lo hi ×ˢ O) :=
    hρ.mono (prod_mono (Ioo_subset_Icc_self.trans hKD) Subset.rfl)
  have hρneS : ∀ p ∈ Ioo lo hi ×ˢ O, ρ p.1 p.2 ≠ 0 := fun p hp =>
    (densityOnEuclid_pos (g p.1) α (hOs (subset_closure hp.2))).ne'
  have hnormalized : ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo lo hi ×ˢ O →
      (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μProd) =
        (∑ j, ∫ p, P j p * fderiv ℝ (fun z => φ z / ρ z.1 z.2) p
          (0, EuclideanSpace.single j 1) ∂μProd) - ∫ p, Hsrc p * φ p ∂μProd := by
    intro φ hφ hφc hφs
    apply normalize_ricci_chart_identity (isOpen_Ioo.prod hO) (1, 0)
      (Lp.memLp U) hweighted hρsmooth hρneS hρneAE hρtAE
      (fun ψ => ∑ j, ∫ p, P j p * fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂μProd)
      ?_ hφ hφc hφs
    intro ψ hψ hψc hψs
    have hψhi (y) : ψ (hi, y) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => (hψs hm).1.2.false)
    have hψlo (y) : ψ (lo, y) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => (hψs hm).1.1.false)
    have htest := hweak ψ hψ hψc
      (hψs.trans (prod_mono (subset_univ _) Subset.rfl)) hψhi
    obtain ⟨hT, hSrc, hCurv, hFlux, _, heq⟩ := htest
    change Integrable (fun p => ρ p.1 p.2 * U p * fderiv ℝ ψ p (1, 0)) μProd at hT
    change Integrable (fun p => ρ p.1 p.2 * Hsrc p * ψ p) μProd at hSrc
    change Integrable (fun p => ρ p.1 p.2 * Sc p * U p * ψ p) μProd at hCurv
    change Integrable (fun p => ∑ i, ∑ j, A p.1 i j p.2 * DU i p *
      fderiv ℝ (fun y => ψ (p.1, y)) p.2 (EuclideanSpace.single j 1)) μProd at hFlux
    change (∫ p, ρ p.1 p.2 * U p * fderiv ℝ ψ p (1, 0) +
      ρ p.1 p.2 * Hsrc p * ψ p - ρ p.1 p.2 * Sc p * U p * ψ p -
      (∑ i, ∑ j, A p.1 i j p.2 * DU i p *
        fderiv ℝ (fun y => ψ (p.1, y)) p.2 (EuclideanSpace.single j 1)) ∂μProd) =
      -(∫ y in O, ρ lo y * R f₀ y * ψ (lo, y)) at heq
    have hid : (∫ p, ρ p.1 p.2 * (Hsrc p - Sc p * U p) * ψ p ∂μProd) =
        (∫ p, ρ p.1 p.2 * Hsrc p * ψ p ∂μProd) -
          ∫ p, ρ p.1 p.2 * Sc p * U p * ψ p ∂μProd := by
      rw [← integral_sub hSrc hCurv]
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by ring
    have hzero : (∫ y in O, ρ lo y * R f₀ y * ψ (lo, y)) = 0 := by
      simp only [hψlo, mul_zero, integral_zero]
    have hflux := coefficient_flux_integral (fun i j p => A p.1 i j p.2)
      hcoef DU P hP hψ hψc
    have hsplit1 := integral_sub ((hT.add hSrc).sub hCurv) hFlux
    have hsplit2 := integral_sub (hT.add hSrc) hCurv
    have hsplit3 := integral_add hT hSrc
    simp only [Pi.add_apply, Pi.sub_apply] at hsplit1 hsplit2 hsplit3
    rw [hsplit1, hsplit2, hsplit3, hzero, neg_zero] at heq
    rw [hflux, hid]
    linarith only [heq]
  have hh := hbound V Hsrc P hP hnormalized
  obtain ⟨Hess, hHess, hHweak, hW⟩ := hh
  have hUslice := Lp.uncurry_compLpL_coeFn (𝕜 := ℝ)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) Q V
  have htimele : volume.restrict (Icc c d) ≤ ν :=
    Measure.restrict_mono (Icc_subset_Icc hlc.le hdh.le) le_rfl
  have hspacele : volume.restrict O₀ ≤ μO :=
    Measure.restrict_mono (subset_closure.trans hO₀O) le_rfl
  refine ⟨Hess, ?_, ?_, ?_, P, hP, hnormalized⟩
  · have hhn : ‖Hsrc‖^2 ≤ Nold * (‖V‖^2 + ‖F‖^2) :=
      (le_add_of_nonneg_left (add_nonneg (sq_nonneg ‖U‖)
        (Finset.sum_nonneg fun i _ => sq_nonneg ‖DU i‖))).trans hnorm
    have hmul := mul_le_mul_of_nonneg_left hhn hCh
    have hx := mul_nonneg hCh (sq_nonneg ‖F‖)
    nlinarith only [hHess, hmul, hx]
  · intro i j
    filter_upwards [hHweak i j, (hDU i).filter_mono (ae_mono htimele)] with t ht hdt
    exact ht.congr_ae ((hdt.filter_mono (ae_mono hspacele)).symm) EventuallyEq.rfl
  · filter_upwards [hW, hUslice.filter_mono (ae_mono htimele)] with t ht hut
    exact (MemWkp_congr_ae (by norm_num : (1 : ℝ≥0∞) ≤ 2) hO₀
      ((hut.filter_mono (ae_mono hspacele)).symm)).mp ht


private lemma divergence_norm_bound {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {ι : Type*} [Fintype ι]
    (A B : ι → ι → Y → ℝ) (hA : ∀ i j, MemLp (A i j) ∞ μ)
    (hB : ∀ i j, MemLp (B i j) ∞ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : ι → Lp ℝ 2 μ) (H : ι → ι → Lp ℝ 2 μ)
      (G : Lp ℝ 2 μ),
      (G =ᵐ[μ] fun p => ∑ i, ∑ j, (A i j p * H i j p + B i j p * V i p)) →
      ‖G‖^2 ≤ C * ((∑ i, ∑ j, ‖H i j‖^2) + ∑ i, ‖V i‖^2) := by
  let MA := fun i j => scalarLpMultiplier (hA i j)
  let MB := fun i j => scalarLpMultiplier (hB i j)
  let C0 := ∑ i, ∑ j, (‖MA i j‖ + ‖MB i j‖)
  have hC0 : 0 ≤ C0 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨C0^2, sq_nonneg C0, ?_⟩
  intro V H G hG
  let T := (∑ i, ∑ j, ‖H i j‖^2) + ∑ i, ‖V i‖^2
  have hTH : 0 ≤ ∑ i, ∑ j, ‖H i j‖^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hTV : 0 ≤ ∑ i, ‖V i‖^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hT : 0 ≤ T := add_nonneg hTH hTV
  have hHn (i j : ι) : ‖H i j‖ ≤ Real.sqrt T := by
    apply (Real.le_sqrt (norm_nonneg _) hT).mpr
    exact ((Finset.single_le_sum (fun k _ => sq_nonneg ‖H i k‖) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg ‖H k l‖)
        (Finset.mem_univ i))).trans (le_add_of_nonneg_right hTV)
  have hVn (i : ι) : ‖V i‖ ≤ Real.sqrt T := by
    apply (Real.le_sqrt (norm_nonneg _) hT).mpr
    exact (Finset.single_le_sum (fun k _ => sq_nonneg ‖V k‖) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left hTH)
  have hterm (i j : ι) : MA i j (H i j) + MB i j (V i) =ᵐ[μ]
      fun p => A i j p * H i j p + B i j p * V i p := by
    filter_upwards [Lp.coeFn_add (MA i j (H i j)) (MB i j (V i)),
      scalarLpMultiplier_coeFn (hA i j) (H i j),
      scalarLpMultiplier_coeFn (hB i j) (V i)] with p hp hpa hpb
    exact hp.trans (congrArg₂ (fun x y : ℝ => x + y) hpa hpb)
  have heq : G = ∑ i, ∑ j, (MA i j (H i j) + MB i j (V i)) := by
    apply Lp.ext
    filter_upwards [hG, Lp.coeFn_finsetSum Finset.univ
      (fun i => ∑ j, (MA i j (H i j) + MB i j (V i))),
      ae_all_iff.mpr (fun i => Lp.coeFn_finsetSum Finset.univ
        (fun j => MA i j (H i j) + MB i j (V i))),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hterm i))] with p hp hsum hi hij
    simp only [Finset.sum_apply] at hsum hi
    rw [hp, hsum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hi i]
    exact Finset.sum_congr rfl fun j _ => (hij i j).symm
  have hn : ‖G‖ ≤ C0 * Real.sqrt T := by
    rw [heq]
    calc
      _ ≤ ∑ i, ∑ j, ‖MA i j (H i j) + MB i j (V i)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i, ∑ j, (‖MA i j‖ + ‖MB i j‖) * Real.sqrt T := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        apply (norm_add_le _ _).trans
        calc
          _ ≤ ‖MA i j‖ * ‖H i j‖ + ‖MB i j‖ * ‖V i‖ :=
            add_le_add ((MA i j).le_opNorm _) ((MB i j).le_opNorm _)
          _ ≤ ‖MA i j‖ * Real.sqrt T + ‖MB i j‖ * Real.sqrt T :=
            add_le_add (mul_le_mul_of_nonneg_left (hHn i j) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hVn i) (norm_nonneg _))
          _ = _ := (add_mul _ _ _).symm
      _ = C0 * Real.sqrt T := by simp only [C0, Finset.sum_mul]
  have hn2 := pow_le_pow_left₀ (norm_nonneg G) hn 2
  simpa only [mul_pow, Real.sq_sqrt hT] using hn2


omit [FiniteDimensional ℝ E] in
private lemma normalized_time_derivative {a b : ℝ} {O : Set Eucl} (hO : IsOpen O)
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    {ρ : ℝ × Eucl → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ (Ioo a b ×ˢ O))
    (hρne : ∀ p ∈ Ioo a b ×ˢ O, ρ p ≠ 0)
    (hρinv : MemLp (fun p => (ρ p)⁻¹) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hA : ∀ i j, MemLp (A i j) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hDA : ∀ i j, MemLp
      (fun p => fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1)) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hAs : ∀ i j, ∀ᵐ t ∂volume.restrict (Icc a b), ContDiffOn ℝ ∞
      (fun x => A i j (t, x)) O) :
    let μ := (volume.restrict (Icc a b)).prod (volume.restrict O)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U f : Lp ℝ 2 μ)
      (V : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ)
      (H : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
    (∀ i j, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv j
      (fun x => H i j (t, x)) (fun x => V i (t, x)) O) →
    (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ O →
      (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ) =
        (∑ i, ∑ j, ∫ p, A i j p * V i p *
          fderiv ℝ (fun z => φ z / ρ z) p (0, EuclideanSpace.single j 1) ∂μ) -
            ∫ p, f p * φ p ∂μ) →
    ∃ Dt : Lp ℝ 2 μ,
      ‖Dt‖^2 ≤ C * ((∑ i, ∑ j, ‖H i j‖^2) + (∑ i, ‖V i‖^2) + ‖f‖^2) ∧
      (Dt =ᵐ[μ] fun p => (ρ p)⁻¹ *
        (∑ i, ∑ j, (A i j p * H i j p +
          fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * V i p)) + f p) ∧
      ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ O →
        Integrable (fun p => U p * fderiv ℝ φ p (1, 0)) μ ∧
        Integrable (fun p => Dt p * φ p) μ ∧
        (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ) = -∫ p, Dt p * φ p ∂μ := by
  intro μ
  let DA := fun i j (p : ℝ × Eucl) => fderiv ℝ (fun x => A i j (p.1, x)) p.2
    (EuclideanSpace.single j 1)
  have hdivnorm := divergence_norm_bound A DA hA hDA
  obtain ⟨Cg, hCg, hdivnorm⟩ := hdivnorm
  let Mρ := scalarLpMultiplier hρinv
  let C := 2 * ‖Mρ‖^2 * Cg + 2
  have hC : 0 ≤ C := add_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (sq_nonneg ‖Mρ‖)) hCg) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro U f V H hH hweak
  have hdiv := exists_lp_divergence_of_weakPartials (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hO V H hA hDA hAs hH
  obtain ⟨G, hG, hGweak⟩ := hdiv
  let Dt := Mρ G + f
  have hDteq : Dt =ᵐ[μ] fun p => (ρ p)⁻¹ * G p + f p := by
    filter_upwards [Lp.coeFn_add (Mρ G) f, scalarLpMultiplier_coeFn hρinv G] with p hp hρp
    exact hp.trans (congrArg (fun z : ℝ => z + f p) hρp)
  refine ⟨Dt, ?_, ?_, ?_⟩
  · have hn : ‖Dt‖ ≤ ‖Mρ‖ * ‖G‖ + ‖f‖ :=
      (norm_add_le _ _).trans (add_le_add_left (Mρ.le_opNorm G) _)
    have hn2 := pow_le_pow_left₀ (norm_nonneg Dt) hn 2
    have hg2 := hdivnorm V H G hG
    have hscale := mul_le_mul_of_nonneg_left hg2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg ‖Mρ‖))
    have hTH : 0 ≤ ∑ i, ∑ j, ‖H i j‖^2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hTV : 0 ≤ ∑ i, ‖V i‖^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have he := mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg ‖Mρ‖)) hCg) (sq_nonneg ‖f‖)
    dsimp only [C]
    nlinarith only [hn2, hscale, he, hTH, hTV, sq_nonneg (‖Mρ‖ * ‖G‖ - ‖f‖)]
  · filter_upwards [hDteq, hG] with p hp hgp
    exact hp.trans (congrArg (fun z : ℝ => (ρ p)⁻¹ * z + f p) hgp)
  · intro φ hφ hφc hφs
    have hUloc := (Lp.memLp U).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hDtloc := (Lp.memLp Dt).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hGloc := (Lp.memLp G).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hfloc := (Lp.memLp f).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hI := hUloc.integrable_smul_right_of_hasCompactSupport
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hφc.fderiv_apply (𝕜 := ℝ) (1, 0))
    have hJ := hDtloc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
    refine ⟨hI, hJ, ?_⟩
    let ψ := fun p : ℝ × Eucl => φ p / ρ p
    have hsupp : tsupport ψ ⊆ tsupport φ := by
      simpa only [ψ, div_eq_mul_inv] using
        (tsupport_mul_subset_left (f := φ) (g := fun p => (ρ p)⁻¹))
    have hψc : HasCompactSupport ψ := hφc.of_isClosed_subset (isClosed_tsupport ψ) hsupp
    have hψ : ContDiff ℝ ∞ ψ :=
      (hφ.contDiffOn.div hρ hρne).contDiff_of_tsupport_subset
        (isOpen_Ioo.prod hO) (hsupp.trans hφs)
    have hdivψ := hGweak ψ hψ hψc
      (hsupp.trans (hφs.trans (prod_mono (subset_univ _) Subset.rfl)))
    have hweakφ := hweak φ hφ hφc hφs
    have hGF := hGloc.integrable_smul_right_of_hasCompactSupport hψ.continuous hψc
    have hfI := hfloc.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
    have heq : (∫ p, Dt p * φ p ∂μ) =
        (∫ p, G p * ψ p ∂μ) + ∫ p, f p * φ p ∂μ := by
      calc
        _ = ∫ p, (G p * ψ p + f p * φ p) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hDteq] with p hp
          rw [hp]
          dsimp only [ψ]
          ring
        _ = _ := integral_add hGF hfI
    rw [heq]
    change (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ) = -((∫ p, G p * ψ p ∂μ) + _)
    linarith only [hweakφ, hdivψ]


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

omit [T2Space M] [SigmaCompactSpace M] in
private lemma metric_inner_coefficient_bounds {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {a b : ℝ} (hKD : Icc a b ⊆ D.regular) (α : M)
    {O O₀ : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O) :
    let μ := (volume.restrict (Icc a b)).prod (volume.restrict O₀)
    (MemLp (fun p : ℝ × Eucl => (densityOnEuclid (g p.1) α p.2)⁻¹) ∞ μ) ∧
    (∀ i j, MemLp (fun p : ℝ × Eucl => weightedInvGramOnEuclid (g p.1) α i j p.2) ∞ μ) ∧
    (∀ i j, MemLp (fun p : ℝ × Eucl =>
      fderiv ℝ (weightedInvGramOnEuclid (g p.1) α i j) p.2 (EuclideanSpace.single j 1)) ∞ μ) ∧
    (∀ i j, ∀ᵐ t ∂volume.restrict (Icc a b),
      ContDiffOn ℝ ∞ (weightedInvGramOnEuclid (g t) α i j) O₀) := by
  intro μ
  have hO₀c : IsCompact (closure O₀) :=
    hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)
  have htarget : closure O₀ ⊆ Chart.chartTargetEuclid (I := I) α :=
    hO₀O.trans (subset_closure.trans hOs)
  have htargetO : O ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target := by
    simpa only [Chart.chartTargetEuclid,
      (isOpen_extChartAt_target (I := I) α).interior_eq] using subset_closure.trans hOs
  have hr := (densityOnEuclid_family_continuousOn
    (G := nativeMetricFamily D g) hg hKD α).mono (prod_mono Subset.rfl htarget)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact compact_product_memLp_top hO₀.measurableSet hO₀c
      (hr.inv₀ fun p hp => (densityOnEuclid_pos (g p.1) α (htarget hp.2)).ne')
  · intro i j
    exact compact_product_memLp_top hO₀.measurableSet hO₀c
      ((weightedInvGramOnEuclid_family_contDiffOn
        (G := nativeMetricFamily D g) hg hKD α htargetO i j).continuousOn.mono
          (prod_mono Subset.rfl hO₀O))
  · intro i j
    exact compact_product_memLp_top hO₀.measurableSet hO₀c
      (((weightedInvGramOnEuclid_family_fderiv_contDiffOn
        (G := nativeMetricFamily D g) hg hKD α hO htargetO i j).clm_apply
          (contDiffOn_const (c := EuclideanSpace.single j 1))).continuousOn.mono
            (prod_mono Subset.rfl hO₀O))
  · intro i j
    exact Eventually.of_forall fun t =>
      (weightedInvGramOnEuclid_contDiffOn (g t) α i j).mono (subset_closure.trans htarget)


omit [FiniteDimensional ℝ E] in
private lemma coefficient_flux_sum_integral {μ : Measure (ℝ × Eucl)}
    [IsLocallyFiniteMeasure μ]
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (hA : ∀ i j, MemLp (A i j) ∞ μ)
    (V P : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ)
    (hP : ∀ j, P j =ᵐ[μ] fun p => ∑ i, A i j p * V i p)
    {φ : ℝ × Eucl → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∑ j, ∫ p, P j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) =
      ∑ i, ∑ j, ∫ p, A i j p * V i p *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ := by
  have hint (i j : Fin (Module.finrank ℝ E)) : Integrable (fun p =>
      A i j p * V i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)) μ :=
    ((hA i j).fun_mul (r := 2) (Lp.memLp _)).locallyIntegrable (by norm_num)
      |>.integrable_smul_right_of_hasCompactSupport
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hφc.fderiv_apply (𝕜 := ℝ) (0, EuclideanSpace.single j 1))
  calc
    _ = ∑ j, ∫ p, ∑ i, A i j p * V i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ := by
      apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      filter_upwards [hP j] with p hp
      rw [hp, Finset.sum_mul]
    _ = ∑ j, ∑ i, ∫ p, A i j p * V i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ := by
      apply Finset.sum_congr rfl
      intro j _
      exact integral_finsetSum _ (fun i _ => hint i j)
    _ = _ := Finset.sum_comm

/-- Interior product-L² spatial Hessian and time derivative for the original native weak
scalar trajectory on a smooth Ricci-flow slab, with geometry-first bounds. -/
theorem scalarWeakBoundaryInteriorRegularity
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
      ∃ Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 ν₀,
        ∃ Dt : Lp ℝ 2 ν₀,
          (‖Dt‖ ^ 2 + (∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤
            N * (‖V‖ ^ 2 + ‖F‖ ^ 2)) ∧
          (∀ i j, ∀ᵐ t ∂volume.restrict (Icc c d),
            _root_.DeGiorgi.HasWeakPartialDeriv j
              (fun y => Hess i j (t,y)) (fun y => DU i (t,y)) O₀) ∧
          (∀ᵐ t ∂volume.restrict (Icc c d),
            DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 2
              (fun y => U (t,y)) O₀) ∧
          (Dt =ᵐ[ν₀] fun p => (ρ p.1 p.2)⁻¹ *
            (∑ i, ∑ j, (A p.1 i j p.2 * Hess i j p +
              fderiv ℝ (fun y => A p.1 i j y) p.2 (EuclideanSpace.single j 1) * DU i p)) +
                Hsrc p) ∧
          ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo c d ×ˢ O₀ →
            Integrable (fun p => U p * fderiv ℝ φ p (1,0)) ν₀ ∧
            Integrable (fun p => Dt p * φ p) ν₀ ∧
            (∫ p, U p * fderiv ℝ φ p (1,0) ∂ν₀) = -∫ p, Dt p * φ p ∂ν₀ := by
  intro μ₀ L X K ν μO μProd ν₀ pt μ e R Q ρ A
  have hHessian := actual_metric_chart_hessian g₀ hg hlt hKD hb hpde α hO hOc hOs
    hlc hcd hdh hO₀ hO₀O
  obtain ⟨Ch, hCh, hHessian⟩ := hHessian
  have hlocal := scalarWeakBoundaryChartEquation g₀ hg hlt hKD hb hpde α hO hOc hOs
  obtain ⟨hρ, _hA, _hρt, Nold, hNold, _hρN, _hAl, _hAu, hdata⟩ := hlocal
  have hKD₀ : Icc c d ⊆ D.regular := (Icc_subset_Icc hlc.le hdh.le).trans hKD
  have hcoeff := metric_inner_coefficient_bounds hg hKD₀ α hO hOc hOs hO₀ hO₀O
  obtain ⟨hrinv, hA₀, hDA₀, hAs₀⟩ := hcoeff
  have hρ₀ : ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => ρ p.1 p.2) (Ioo c d ×ˢ O₀) :=
    hρ.mono (prod_mono (Ioo_subset_Icc_self.trans hKD₀) (subset_closure.trans hO₀O))
  have hρne₀ : ∀ p ∈ Ioo c d ×ˢ O₀, ρ p.1 p.2 ≠ 0 := fun p hp =>
    (densityOnEuclid_pos (g p.1) α (hOs (subset_closure (hO₀O (subset_closure hp.2))))).ne'
  have htime := normalized_time_derivative hO₀ (fun i j p => A p.1 i j p.2)
    hρ₀ hρne₀ hrinv hA₀ hDA₀ hAs₀
  obtain ⟨Ct, hCt, htime⟩ := htime
  let N := 1 + Ch + Ct * (Ch + Nold)
  have hN : 1 ≤ N := by
    have hN0 : 0 ≤ Nold := zero_le_one.trans hNold
    exact le_add_of_nonneg_right (mul_nonneg hCt (add_nonneg hCh hN0))
      |>.trans' (le_add_of_nonneg_right hCh)
  refine ⟨N, hN, ?_⟩
  intro f₀ F V hw U DU Hsrc
  have hh := hHessian f₀ F V hw
  obtain ⟨Hess, hHess, hHweak, hW, P, hP, hnormalized⟩ := hh
  have hd := hdata f₀ F V hw
  obtain ⟨hnorm, _hRf, _hU, _hH, _hDU, _hpart, _hweighted, _hweak⟩ := hd
  have htimele : volume.restrict (Icc c d) ≤ ν :=
    Measure.restrict_mono (Icc_subset_Icc hlc.le hdh.le) le_rfl
  have hspacele : volume.restrict O₀ ≤ μO :=
    Measure.restrict_mono (subset_closure.trans hO₀O) le_rfl
  have hle : ν₀ ≤ μProd := Measure.prod_mono htimele hspacele
  have hres : ν₀ = μProd.restrict (Icc c d ×ˢ O₀) :=
    inner_product_measure (Icc_subset_Icc hlc.le hdh.le) (subset_closure.trans hO₀O)
  let U₀ := smallerLp hle U
  let f := smallerLp hle Hsrc
  let V₀ := fun i => smallerLp hle (DU i)
  let P₀ := fun j => smallerLp hle (P j)
  have hU₀ : U₀ =ᵐ[ν₀] U := smallerLp_coeFn hle U
  have hf : f =ᵐ[ν₀] Hsrc := smallerLp_coeFn hle Hsrc
  have hV₀ (i) : V₀ i =ᵐ[ν₀] DU i := smallerLp_coeFn hle (DU i)
  have hP₀ : ∀ j, P₀ j =ᵐ[ν₀] fun p => ∑ i, A p.1 i j p.2 * V₀ i p := by
    intro j
    filter_upwards [smallerLp_coeFn hle (P j), (hP j).filter_mono (ae_mono hle),
      ae_all_iff.mpr hV₀] with p hp hpj hv
    exact hp.trans (hpj.trans (Finset.sum_congr rfl fun i _ =>
      congrArg (fun z : ℝ => A p.1 i j p.2 * z) (hv i).symm))
  have hH₀ : ∀ i j, ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv j
      (fun x => Hess i j (t, x)) (fun x => V₀ i (t, x)) O₀ := by
    intro i j
    filter_upwards [hHweak i j, Measure.ae_ae_of_ae_prod (hV₀ i)] with t ht hvt
    have hvt' : (fun x => V₀ i (t, x)) =ᵐ[volume.restrict O₀]
        fun x => DU i (t, x) := hvt
    exact ht.congr_ae hvt'.symm EventuallyEq.rfl
  have hnormweak : ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo c d ×ˢ O₀ →
      (∫ p, U₀ p * fderiv ℝ φ p (1, 0) ∂ν₀) =
        (∑ i, ∑ j, ∫ p, A p.1 i j p.2 * V₀ i p *
          fderiv ℝ (fun z => φ z / ρ z.1 z.2) p
            (0, EuclideanSpace.single j 1) ∂ν₀) - ∫ p, f p * φ p ∂ν₀ := by
    intro φ hφ hφc hφs
    let ψ := fun p : ℝ × Eucl => φ p / ρ p.1 p.2
    have hsupp : tsupport ψ ⊆ tsupport φ := by
      simpa only [ψ, div_eq_mul_inv] using
        (tsupport_mul_subset_left (f := φ) (g := fun p => (ρ p.1 p.2)⁻¹))
    have hψc : HasCompactSupport ψ := hφc.of_isClosed_subset (isClosed_tsupport ψ) hsupp
    have hψ : ContDiff ℝ ∞ ψ :=
      (hφ.contDiffOn.div hρ₀ hρne₀).contDiff_of_tsupport_subset
        (isOpen_Ioo.prod hO₀) (hsupp.trans hφs)
    have hφC : tsupport φ ⊆ Icc c d ×ˢ O₀ :=
      hφs.trans (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hweakφ := hnormalized φ hφ hφc
      (hφs.trans (prod_mono (Ioo_subset_Ioo hlc.le hdh.le) (subset_closure.trans hO₀O)))
    have hleft := smallerLp_integral hle hres U (k := fun p => fderiv ℝ φ p (1, 0))
      (subset_closure.trans ((tsupport_fderiv_apply_subset ℝ (1, 0)).trans hφC))
    have hright := smallerLp_integral hle hres Hsrc (k := φ) (subset_closure.trans hφC)
    have hflux := coefficient_flux_sum_integral (fun i j p => A p.1 i j p.2)
      hA₀ V₀ P₀ hP₀ hψ hψc
    have hfluxres : (∑ j, ∫ p, P₀ j p *
        fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂ν₀) =
        ∑ j, ∫ p, P j p * fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂μProd := by
      apply Finset.sum_congr rfl
      intro j _
      exact smallerLp_integral hle hres (P j)
        (k := fun p => fderiv ℝ ψ p (0, EuclideanSpace.single j 1)) (subset_closure.trans
        ((tsupport_fderiv_apply_subset ℝ (0, EuclideanSpace.single j 1)).trans
          (hsupp.trans hφC)))
    rw [← hflux, hfluxres, hright, hleft]
    exact hweakφ
  have hDt := htime U₀ f V₀ Hess hH₀ hnormweak
  obtain ⟨Dt, hDtnorm, hDteq, hDtweak⟩ := hDt
  have hDUnorm : (∑ i, ‖V₀ i‖^2) ≤ ∑ i, ‖DU i‖^2 :=
    Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle (DU i)) 2
  have hfnorm : ‖f‖^2 ≤ ‖Hsrc‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle Hsrc) 2
  refine ⟨Hess, Dt, ?_, hHweak, hW, ?_, ?_⟩
  · have hdata0 : (∑ i, ‖DU i‖^2) + ‖Hsrc‖^2 ≤ Nold * (‖V‖^2 + ‖F‖^2) := by
      apply le_trans _ hnorm
      linarith only [sq_nonneg ‖U‖]
    have hm1 := mul_le_mul_of_nonneg_left hHess hCt
    have hm2 := mul_le_mul_of_nonneg_left (hDUnorm.trans (le_refl _)) hCt
    have hm3 := mul_le_mul_of_nonneg_left hfnorm hCt
    have hm4 := mul_le_mul_of_nonneg_left hdata0 hCt
    dsimp only [N]
    nlinarith only [hDtnorm, hm1, hm2, hm3, hm4, hHess, sq_nonneg ‖V‖, sq_nonneg ‖F‖]
  · filter_upwards [hDteq, hf, ae_all_iff.mpr hV₀] with p hp hfp hvp
    refine hp.trans ?_
    rw [hfp]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hvp i]
  · intro φ hφ hφc hφs
    obtain ⟨hI, hJ, hEq⟩ := hDtweak φ hφ hφc hφs
    have heq : (fun p => U₀ p * fderiv ℝ φ p (1, 0)) =ᵐ[ν₀]
        fun p => U p * fderiv ℝ φ p (1, 0) :=
      hU₀.mono fun p hp => congrArg (fun z : ℝ => z * fderiv ℝ φ p (1, 0)) hp
    exact ⟨hI.congr heq, hJ, (integral_congr_ae heq).symm.trans hEq⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
