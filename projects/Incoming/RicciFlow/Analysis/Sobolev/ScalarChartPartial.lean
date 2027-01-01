/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarTensorEnergy
import RicciFlow.Analysis.Integration.L2.ScalarCompletion
import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.H1Compl
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartFrameBounds
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Local coordinate partials on the native scalar H¹ completion

Compact smooth scalar tensors have bounded coordinate partials in chart-local L².
Their native continuous linear maps extend uniquely to the H¹ completion.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma scalar_compact (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensorH1 g 0 0) :
    HasCompactSupport (TensorRSField.scalar0 S.toCcTensor.toSection) := by
  apply HasCompactSupport.of_support_subset_isCompact S.toCcTensor.hasCompactSupport
  intro x hx
  apply subset_tsupport S.toCcTensor.toFun
  rw [Function.mem_support] at hx ⊢
  intro hzero
  apply hx
  unfold TensorRSField.scalar0 TensorRSField.rs0 Tensor0SField.toScalarField
  change (S.toCcTensor.toFun x)
    (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) 1) Fin.elim0 = 0
  rw [hzero]
  rfl

private lemma gradient_length_memLp (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensorH1 g 0 0) :
    MemLp (fun x => Real.sqrt (g.inner x
      (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
      (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x))) 2
      (riemannianVolumeMeasure I M g) := by
  let f : C^∞⟮I, M; ℝ⟯ :=
    ⟨TensorRSField.scalar0 S.toCcTensor.toSection,
      TensorRSField.scalar0_smooth S.toCcTensor.toSection⟩
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  apply (TangentBundle.continuous_g_inner_of_smooth_sections g
    (gradG g f) (gradG g f)).sqrt.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (scalar_compact g S)
  intro x hx
  apply support_gradFun_subset g f
  intro hz
  apply hx
  change Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) = 0
  change gradFun g f x = 0 at hz
  rw [hz, map_zero, Real.sqrt_zero]

private lemma norm_toLp_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma gradient_length_norm_le (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensorH1 g 0 0) :
    ‖(gradient_length_memLp g S).toLp _‖ ≤ ‖S‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [norm_toLp_sq, ← real_inner_self_eq_norm_sq,
    SmoothCcTensorH1.inner_eq_scalar0_energy]
  have heq : (fun x => (Real.sqrt (g.inner x
      (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
      (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x))) ^ 2) =
      (fun x => g.inner x
        (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
        (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)) := by
    funext x
    exact Real.sq_sqrt (metric_inner_self_nonneg g x _)
  rw [heq]
  exact le_add_of_nonneg_left (integral_nonneg (fun x => mul_self_nonneg _))

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma raw_contDiffOn (α : M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (Chart.chartPushedRaw I α f) (Chart.chartTargetEuclid (I := I) α) := by
  have h := (scalarOnE_contDiffOn α hf).comp
    (toEuclidean (E := E)).symm.contDiff.contDiffOn
    (show MapsTo (toEuclidean (E := E)).symm
      (Chart.chartTargetEuclid (I := I) α) (extChartAt I α).target from by
        rintro y ⟨z, hz, rfl⟩
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz)
  apply h.congr
  intro y hy
  exact Chart.chartPushedRaw_apply_of_mem α f hy

omit [T2Space M] [SigmaCompactSpace M] in
private lemma raw_partial_eq (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (i : Fin (Module.finrank ℝ E)) {y : Eucl}
    (hy : y ∈ Chart.chartTargetEuclid (I := I) α) :
    fderiv ℝ (Chart.chartPushedRaw I α f) y (EuclideanSpace.single i 1) =
      g.inner ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (gradFun g f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        (chartBasisVecFiber (I := I) α i
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) := by
  have hyt : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    obtain ⟨z, hz, rfl⟩ := hy
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
  have heq : Chart.chartPushedRaw I α f =ᶠ[𝓝 y]
      (scalarOnE (I := I) α f) ∘ (toEuclidean (E := E)).symm := by
    filter_upwards [(Chart.chartTargetEuclid_isOpen (I := I) α).mem_nhds hy] with z hz
    exact Chart.chartPushedRaw_apply_of_mem α f hz
  have hd0 := ((scalarOnE_contDiffOn α hf).contDiffAt
    ((isOpen_extChartAt_target (I := I) α).mem_nhds hyt)).differentiableAt (by simp)
  have hd := hd0.hasFDerivAt.comp y (toEuclidean (E := E)).symm.hasFDerivAt
  rw [heq.fderiv_eq, hd.fderiv, ContinuousLinearMap.comp_apply]
  rw [inner_gradFun, mfderiv_chartBasisVecFiber_of_mdifferentiableAt α
    (hf.mdifferentiable (by simp) _)
    (Chart.symm_toEuclidean_symm_mem_chartAtSource α hy)]
  · rw [(extChartAt I α).right_inv hyt]
    simp only [partialDeriv, chartModelBasis_apply, ContinuousLinearEquiv.coe_coe]
  · rw [(extChartAt I α).right_inv hyt, (isOpen_extChartAt_target (I := I) α).interior_eq]
    exact hyt


omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma local_geometry (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ∃ j R : ℝ, 0 < j ∧ 0 < R ∧
      (∀ y ∈ closure O, j ≤ chartDensity g α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ∧
      (∀ y ∈ closure O, ∀ i : Fin (Module.finrank ℝ E),
        Real.sqrt (g.inner ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (chartBasisVecFiber (I := I) α i
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
          (chartBasisVecFiber (I := I) α i
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) ≤ R) := by
  let D := (toEuclidean (E := E)).symm '' closure O
  have hD : IsCompact D := hOc.image (toEuclidean (E := E)).symm.continuous
  have hDt : D ⊆ (extChartAt I α).target := by
    rintro z ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hOs hy
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
  let K := (extChartAt I α).symm '' D
  have hK : IsCompact K := hD.image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) α).mono hDt)
  have hKb : K ⊆ (trivializationAt E (TangentSpace I) α).baseSet := by
    rintro x ⟨z, hz, rfl⟩
    rw [trivializationAt_baseSet_eq_chartAt_source]
    simpa only [extChartAt_source] using (extChartAt I α).map_target (hDt hz)
  obtain ⟨R, hR, hRb⟩ := exists_pos_bound_chartBasisVec_on_compact g α hK hKb
  have hj : ∃ j : ℝ, 0 < j ∧ ∀ z ∈ D,
      j ≤ chartDensity g α ((extChartAt I α).symm z) := by
    by_cases hne : D.Nonempty
    · exact Chart.exists_inf_chartDensity_on_compact g α hD hne hDt
    · exact ⟨1, zero_lt_one, fun z hz => False.elim (hne ⟨z, hz⟩)⟩
  obtain ⟨j, hj, hjb⟩ := hj
  exact ⟨j, R, hj, hR, fun y hy => hjb _ ⟨y, hy, rfl⟩,
    fun y hy i => hRb _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ i⟩

omit [I.Boundaryless] in
private lemma restriction_rep (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {f : M → ℝ} (hf : MemLp f 2 (riemannianVolumeMeasure I M g)) :
    (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (hf.toLp f) : Eucl → ℝ)
      =ᵐ[volume.restrict O] fun y => f
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) :=
  (chartRestrictionLp_coeFn g α hO.measurableSet hOc hOs 2 _).trans
    (ae_chartInverse_of_ae g α hO.measurableSet hOc hOs hf.coeFn_toLp)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma raw_partial_measurable (α : M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {O : Set Eucl} (hO : IsOpen O)
    (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α)
    (i : Fin (Module.finrank ℝ E)) :
    AEStronglyMeasurable
      (fun y => fderiv ℝ (Chart.chartPushedRaw I α f) y (EuclideanSpace.single i 1))
      (volume.restrict O) := by
  have hd := (raw_contDiffOn α hf).continuousOn_fderiv_of_isOpen
    (Chart.chartTargetEuclid_isOpen (I := I) α) (by simp)
  exact (hd.clm_apply continuousOn_const).mono hOs |>.aestronglyMeasurable hO.measurableSet


private lemma partial_memLp_norm (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    {R : ℝ} (hR : 0 ≤ R)
    (hRb : ∀ y ∈ closure O, ∀ i : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (chartBasisVecFiber (I := I) α i
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        (chartBasisVecFiber (I := I) α i
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) ≤ R)
    (i : Fin (Module.finrank ℝ E)) (S : SmoothCcTensorH1 g 0 0) :
    ∃ hb : MemLp (fun y => fderiv ℝ
        (Chart.chartPushedRaw I α (TensorRSField.scalar0 S.toCcTensor.toSection)) y
        (EuclideanSpace.single i 1)) 2 (volume.restrict O),
      ‖hb.toLp _‖ ≤ R * ‖chartRestrictionLp g α hO.measurableSet hOc hOs 2‖ * ‖S‖ := by
  let f := TensorRSField.scalar0 S.toCcTensor.toSection
  let h := fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))
  let b := fun y => fderiv ℝ (Chart.chartPushedRaw I α f) y (EuclideanSpace.single i 1)
  let C := chartRestrictionLp g α hO.measurableSet hOc hOs 2
  let U := (gradient_length_memLp g S).toLp h
  have hU := restriction_rep g α hO hOc hOs (gradient_length_memLp g S)
  have hbound : ∀ᵐ y ∂volume.restrict O, ‖b y‖ ≤ R * ‖C U y‖ := by
    filter_upwards [hU, ae_restrict_mem hO.measurableSet] with y hy hyO
    rw [hy, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    change |fderiv ℝ (Chart.chartPushedRaw I α f) y (EuclideanSpace.single i 1)| ≤ _
    rw [raw_partial_eq g α (TensorRSField.scalar0_smooth S.toCcTensor.toSection) i
      (hOs (subset_closure hyO))]
    exact (Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt g _ _ _).trans
      (by simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left (hRb y (subset_closure hyO) i) (Real.sqrt_nonneg _))
  have hb : MemLp b 2 (volume.restrict O) :=
    (Lp.memLp (C U)).of_le_mul
      (raw_partial_measurable α (TensorRSField.scalar0_smooth S.toCcTensor.toSection)
        hO (subset_closure.trans hOs) i) hbound
  refine ⟨hb, ?_⟩
  calc
    ‖hb.toLp b‖ ≤ R * ‖C U‖ := Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [hb.coeFn_toLp, hbound] with y hy hyb
      rwa [hy])
    _ ≤ R * (‖C‖ * ‖U‖) := mul_le_mul_of_nonneg_left (C.le_opNorm U) hR
    _ ≤ R * (‖C‖ * ‖S‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (gradient_length_norm_le g S) (norm_nonneg C)) hR
    _ = _ := (mul_assoc _ _ _).symm

private lemma partial_memLp (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (i : Fin (Module.finrank ℝ E)) (S : SmoothCcTensorH1 g 0 0) :
    MemLp (fun y => fderiv ℝ
      (Chart.chartPushedRaw I α (TensorRSField.scalar0 S.toCcTensor.toSection)) y
      (EuclideanSpace.single i 1)) 2 (volume.restrict O) := by
  obtain ⟨j, R, _, hR, _, hRb⟩ := local_geometry g α hOc hOs
  exact (partial_memLp_norm g α hO hOc hOs hR.le hRb i S).choose


omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma raw_add (α : M) (f k : M → ℝ) :
    Chart.chartPushedRaw I α (f + k) =
      Chart.chartPushedRaw I α f + Chart.chartPushedRaw I α k := by
  funext y
  by_cases hy : y ∈ Chart.chartTargetEuclid (I := I) α
  · simp only [Pi.add_apply, Chart.chartPushedRaw_apply_of_mem α _ hy]
  · simp only [Pi.add_apply, Chart.chartPushedRaw_apply_of_notMem α _ hy, zero_add]

omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma raw_smul (α : M) (c : ℝ) (f : M → ℝ) :
    Chart.chartPushedRaw I α (c • f) = c • Chart.chartPushedRaw I α f := by
  funext y
  by_cases hy : y ∈ Chart.chartTargetEuclid (I := I) α
  · simp only [Pi.smul_apply, Chart.chartPushedRaw_apply_of_mem α _ hy]
  · simp only [Pi.smul_apply, Chart.chartPushedRaw_apply_of_notMem α _ hy, smul_zero]

private def partialLinear (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (i : Fin (Module.finrank ℝ E)) :
    SmoothCcTensorH1 g 0 0 →ₗ[ℝ] Lp ℝ 2 (volume.restrict O) where
  toFun S := (partial_memLp g α hO hOc hOs i S).toLp _
  map_add' S T := by
    apply Lp.ext
    filter_upwards [(partial_memLp g α hO hOc hOs i (S + T)).coeFn_toLp,
      (partial_memLp g α hO hOc hOs i S).coeFn_toLp,
      (partial_memLp g α hO hOc hOs i T).coeFn_toLp,
      Lp.coeFn_add ((partial_memLp g α hO hOc hOs i S).toLp _)
        ((partial_memLp g α hO hOc hOs i T).toLp _),
      ae_restrict_mem hO.measurableSet] with y hST hS hT ha hy
    rw [hST, ha, Pi.add_apply, hS, hT]
    simp only [SmoothCcTensorH1.toCcTensor_add, SmoothCcTensor.toSection_add,
      TensorRSField.scalar0_add, raw_add]
    have hd (U : SmoothCcTensorH1 g 0 0) :=
      ((raw_contDiffOn α (TensorRSField.scalar0_smooth U.toCcTensor.toSection)).contDiffAt
        ((Chart.chartTargetEuclid_isOpen (I := I) α).mem_nhds
          (hOs (subset_closure hy)))).differentiableAt (by simp)
    rw [fderiv_add (hd S) (hd T)]
    rfl
  map_smul' c S := by
    apply Lp.ext
    filter_upwards [(partial_memLp g α hO hOc hOs i (c • S)).coeFn_toLp,
      (partial_memLp g α hO hOc hOs i S).coeFn_toLp,
      Lp.coeFn_smul c ((partial_memLp g α hO hOc hOs i S).toLp _),
      ae_restrict_mem hO.measurableSet] with y hcS hS hc hy
    simp only [RingHom.id_apply]
    rw [hcS, hc, Pi.smul_apply, hS]
    simp only [SmoothCcTensorH1.toCcTensor_smul, SmoothCcTensor.toSection_smul,
      TensorRSField.scalar0_smul, raw_smul]
    have hd := ((raw_contDiffOn α
      (TensorRSField.scalar0_smooth S.toCcTensor.toSection)).contDiffAt
        ((Chart.chartTargetEuclid_isOpen (I := I) α).mem_nhds
          (hOs (subset_closure hy)))).differentiableAt (by simp)
    rw [fderiv_const_smul hd]
    rfl

/-- Coordinate differentiation on compact scalar tensors, with chart-local L² values. -/
def scalarChartPartialCore (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (i : Fin (Module.finrank ℝ E)) :
    SmoothCcTensorH1 g 0 0 →L[ℝ] Lp ℝ 2 (volume.restrict O) :=
  (partialLinear g α hO hOc hOs i).mkContinuousOfExistsBound (by
    obtain ⟨j, R, _, hR, _, hRb⟩ := local_geometry g α hOc hOs
    refine ⟨R * ‖chartRestrictionLp g α hO.measurableSet hOc hOs 2‖, fun S => ?_⟩
    exact (partial_memLp_norm g α hO hOc hOs hR.le hRb i S).choose_spec)

/-- The raw coordinate partial is the representative of the core map. -/
theorem scalarChartPartialCore_coeFn (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (i : Fin (Module.finrank ℝ E)) (S : SmoothCcTensorH1 g 0 0) :
    (scalarChartPartialCore g α hO hOc hOs i S : Eucl → ℝ) =ᵐ[volume.restrict O]
      fun y => fderiv ℝ
        (Chart.chartPushedRaw I α (TensorRSField.scalar0 S.toCcTensor.toSection)) y
        (EuclideanSpace.single i 1) :=
  (partial_memLp g α hO hOc hOs i S).coeFn_toLp

/-- The coordinate partial on the native H¹ completion is the native completion extension. -/
def scalarChartPartial (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (i : Fin (Module.finrank ℝ E)) :
    TensorH1Compl g 0 0 →L[ℝ] Lp ℝ 2 (volume.restrict O) :=
  (scalarChartPartialCore g α hO hOc hOs i).fromCompletion

/-- Completion does not change the coordinate partial of a compact smooth core element. -/
theorem scalarChartPartial_apply_core (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (i : Fin (Module.finrank ℝ E)) (S : SmoothCcTensorH1 g 0 0) :
    scalarChartPartial g α hO hOc hOs i (smoothToTensorH1Compl g 0 0 S) =
      scalarChartPartialCore g α hO hOc hOs i S :=
  (scalarChartPartialCore g α hO hOc hOs i).fromCompletion_apply_coe S

/-- The compact smooth core determines the local coordinate partial uniquely. -/
theorem scalarChartPartial_unique (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (i : Fin (Module.finrank ℝ E))
    (A : TensorH1Compl g 0 0 →L[ℝ] Lp ℝ 2 (volume.restrict O))
    (hA : ∀ S, A (smoothToTensorH1Compl g 0 0 S) =
      scalarChartPartialCore g α hO hOc hOs i S) :
    A = scalarChartPartial g α hO hOc hOs i :=
  ((scalarChartPartialCore g α hO hOc hOs i).fromCompletion_unique A
    (fun S => (hA S).symm)).symm


private lemma scalar_core (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (S : SmoothCcTensorH1 g 0 0) :
    let q := Chart.chartPushedRaw I α (TensorRSField.scalar0 S.toCcTensor.toSection)
    let C := chartRestrictionLp g α hO.measurableSet hOc hOs 2
    let Q := C.comp ((tensor00ScalarL2Isometry g).toContinuousLinearMap.comp
      (TensorH1ComplToTensorL2 g 0 0))
    MemLp q 2 (volume.restrict O) ∧
      (Q (smoothToTensorH1Compl g 0 0 S) : Eucl → ℝ) =ᵐ[volume.restrict O] q ∧
      ‖Q (smoothToTensorH1Compl g 0 0 S)‖ ≤ ‖C‖ * ‖S‖ := by
  dsimp only
  let hf := SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2
  have heq : (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp
      ((tensor00ScalarL2Isometry g).toContinuousLinearMap.comp
        (TensorH1ComplToTensorL2 g 0 0)) (smoothToTensorH1Compl g 0 0 S) =
      chartRestrictionLp g α hO.measurableSet hOc hOs 2
        (hf.toLp (TensorRSField.scalar0 S.toCcTensor.toSection)) := by
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
    exact congrArg _ (tensor00ScalarL2Isometry_toL2 g S.toCcTensor)
  have hr : (chartRestrictionLp g α hO.measurableSet hOc hOs 2 (hf.toLp _) : Eucl → ℝ)
      =ᵐ[volume.restrict O]
        Chart.chartPushedRaw I α (TensorRSField.scalar0 S.toCcTensor.toSection) := by
    filter_upwards [restriction_rep g α hO hOc hOs hf,
      ae_restrict_mem hO.measurableSet] with y hy hyO
    rw [hy, Chart.chartPushedRaw_apply_of_mem α _ (hOs (subset_closure hyO))]
  rw [heq]
  refine ⟨(memLp_congr_ae hr).mp (Lp.memLp _), hr, ?_⟩
  refine ((chartRestrictionLp g α hO.measurableSet hOc hOs 2).le_opNorm _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Lp.norm_toLp, ← SmoothCcTensor.norm_eq_scalar0_eLpNorm]
  exact SmoothCcTensorH1.l2Norm_le_h1Norm S

/-- Positive geometry witnesses give uniform scalar and coordinate-partial L² estimates.
The chosen density lower bound also controls the actual chart restriction operator.
All maps and constants are fixed before the core or completion element is supplied. -/
theorem exists_scalarChartPartial_bounds
    (g : SmoothRiemannianMetric I M) (α : M)
    (O : Set Eucl) (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
  let Z := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let νO : Measure Z := volume.restrict O
  let κ : Z → M := fun y => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let f : SmoothCcTensorH1 g 0 0 → M → ℝ :=
    fun S => TensorRSField.scalar0 S.toCcTensor.toSection
  let q : SmoothCcTensorH1 g 0 0 → Z → ℝ :=
    fun S => Chart.chartPushedRaw I α (f S)
  let b : Fin (Module.finrank ℝ E) → SmoothCcTensorH1 g 0 0 → Z → ℝ :=
    fun i S y => fderiv ℝ (q S) y (EuclideanSpace.single i 1)
  let ι := smoothToTensorH1Compl (I := I) (M := M) g 0 0
  let Q : TensorH1Compl g 0 0 →L[ℝ] Lp ℝ 2 νO :=
    (chartRestrictionLp g α hO.measurableSet hOc hOs 2).comp
      ((tensor00ScalarL2Isometry g).toContinuousLinearMap.comp
        (TensorH1ComplToTensorL2 (I := I) (M := M) g 0 0))
  ∃ jMin R : ℝ, 0 < jMin ∧ 0 < R ∧
    (∀ y ∈ closure O, jMin ≤ chartDensity g α (κ y)) ∧
    (∀ y ∈ closure O, ∀ i : Fin (Module.finrank ℝ E),
      Real.sqrt (g.inner (κ y) (chartBasisVecFiber (I := I) α i (κ y))
        (chartBasisVecFiber (I := I) α i (κ y))) ≤ R) ∧
    let B := scalarChartPartialCore g α hO hOc hOs
      let D : Fin (Module.finrank ℝ E) →
          TensorH1Compl g 0 0 →L[ℝ] Lp ℝ 2 νO :=
        fun i => (B i).fromCompletion
      (∀ S : SmoothCcTensorH1 g 0 0,
        MemLp (q S) 2 νO ∧ Integrable (fun y => q S y ^ 2) νO ∧
        (Q (ι S) : Z → ℝ) =ᵐ[νO] q S ∧
        ‖Q (ι S)‖ ^ 2 ≤ (1 / jMin) * ‖S‖ ^ 2) ∧
      (∀ (i : Fin (Module.finrank ℝ E)) (S : SmoothCcTensorH1 g 0 0),
        MemLp (b i S) 2 νO ∧ Integrable (fun y => b i S y ^ 2) νO ∧
        (B i S : Z → ℝ) =ᵐ[νO] b i S ∧
        ‖B i S‖ ^ 2 ≤ (R ^ 2 / jMin) * ‖S‖ ^ 2) ∧
      (∀ (i : Fin (Module.finrank ℝ E)) (S : SmoothCcTensorH1 g 0 0),
        D i (ι S) = B i S) ∧
      (∀ (i : Fin (Module.finrank ℝ E)) (a : TensorH1Compl g 0 0),
        ‖D i a‖ ^ 2 ≤ (R ^ 2 / jMin) * ‖a‖ ^ 2) ∧
      (∀ (i : Fin (Module.finrank ℝ E))
          (A : TensorH1Compl g 0 0 →L[ℝ] Lp ℝ 2 νO),
        (∀ S : SmoothCcTensorH1 g 0 0, A (ι S) = B i S) → A = D i)
 := by
  dsimp only
  let C := chartRestrictionLp g α hO.measurableSet hOc hOs 2
  obtain ⟨j₀, R, hj₀, hR, hρ, hRb⟩ := local_geometry g α hOc hOs
  let j := min j₀ (1 / (‖C‖ ^ 2 + 1))
  have hj : 0 < j := lt_min hj₀ (by positivity)
  have hK : ‖C‖ ^ 2 ≤ 1 / j := by
    apply (le_div_iff₀ hj).2
    have hh : j * (‖C‖ ^ 2 + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < ‖C‖ ^ 2 + 1)).mp (min_le_right _ _)
    nlinarith
  have hscalar (S : SmoothCcTensorH1 g 0 0) := scalar_core g α hO hOc hOs S
  have hb (i : Fin (Module.finrank ℝ E)) (S : SmoothCcTensorH1 g 0 0) :
      ‖scalarChartPartialCore g α hO hOc hOs i S‖ ^ 2 ≤
        (R ^ 2 / j) * ‖S‖ ^ 2 := by
    have hnorm : ‖scalarChartPartialCore g α hO hOc hOs i S‖ ≤
        R * ‖C‖ * ‖S‖ :=
      (partial_memLp_norm g α hO hOc hOs hR.le hRb i S).choose_spec
    calc
      _ ≤ (R * ‖C‖ * ‖S‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm
      _ = R ^ 2 * ‖C‖ ^ 2 * ‖S‖ ^ 2 := by ring
      _ ≤ R ^ 2 * (1 / j) * ‖S‖ ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨j, R, hj, hR, fun y hy => (min_le_left _ _).trans (hρ y hy), hRb, ?_, ?_,
    scalarChartPartial_apply_core g α hO hOc hOs, ?_,
    scalarChartPartial_unique g α hO hOc hOs⟩
  · intro S
    refine ⟨(hscalar S).1, (hscalar S).1.integrable_sq, (hscalar S).2.1, ?_⟩
    calc
      _ ≤ (‖C‖ * ‖S‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hscalar S).2.2
      _ = ‖C‖ ^ 2 * ‖S‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (sq_nonneg _)
  · intro i S
    exact ⟨partial_memLp g α hO hOc hOs i S,
      (partial_memLp g α hO hOc hOs i S).integrable_sq,
      scalarChartPartialCore_coeFn g α hO hOc hOs i S, hb i S⟩
  · intro i a
    refine UniformSpace.Completion.induction_on a ?_ (fun S => ?_)
    · exact isClosed_le
        (((scalarChartPartialCore g α hO hOc hOs i).fromCompletion.continuous.norm).pow 2)
        (continuous_const.mul (continuous_norm.pow 2))
    · simpa only [ContinuousLinearMap.fromCompletion_apply_coe,
        UniformSpace.Completion.norm_coe] using hb i S

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
