/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarChartPartial
import RicciFlow.Analysis.Sobolev.ScalarChartMetric

/-!
# Actual local gradients of native scalar H¹ elements

The canonical local coordinate partials reconstruct an actual tangent field.
Compact smooth cores reconstruct their genuine gradient, and native H¹
convergence gives full-sequence convergence in the weighted metric energy.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal Matrix

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev


private lemma tendsto_weighted_sq_sub {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    (C : ℝ) (b d : ℕ → ι → F) (a : ι → F)
    (hb : ∀ i, Tendsto (fun n => b n i) atTop (𝓝 (a i)))
    (hd : ∀ i, Tendsto (fun n => d n i) atTop (𝓝 (a i))) :
    Tendsto (fun n => C * ∑ i, ‖b n i - d n i‖ ^ 2) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => ∑ i, ‖b n i - d n i‖ ^ 2) atTop
      (𝓝 (∑ _i : ι, (0 : ℝ))) :=
    tendsto_finsetSum Finset.univ (fun i _ => by simpa using ((hb i).sub (hd i)).norm.pow 2)
  simpa using tendsto_const_nhds.mul hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
local notation "Idx" => Fin (Module.finrank ℝ E)
local notation "Eucl" => EuclideanSpace ℝ Idx

/-- The actual local metric field of a native H¹ element, defined by its canonical partials. -/
def scalarChartGradient (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a : TensorH1Compl g 0 0) (y : Eucl) :
    TangentSpace I ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) :=
  chartMetricVector g α ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    (fun i => scalarChartPartial g α hO hOc hOs i a y)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma raw_partial_pairing (g : SmoothRiemannianMetric I M) (α : M)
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


/-- A native compact core reconstructs its genuine Riemannian gradient almost everywhere. -/
theorem scalarChartGradient_apply_core (g : SmoothRiemannianMetric I M) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (S : SmoothCcTensorH1 g 0 0) :
    (fun y => (scalarChartGradient g α hO hOc hOs (smoothToTensorH1Compl g 0 0 S) y : E))
      =ᵐ[volume.restrict O] fun y =>
        (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) : E) := by
  have hr (i : Idx) :
      (fun y => scalarChartPartial g α hO hOc hOs i (smoothToTensorH1Compl g 0 0 S) y)
        =ᵐ[volume.restrict O] fun y => fderiv ℝ
          (Chart.chartPushedRaw I α (TensorRSField.scalar0 S.toCcTensor.toSection)) y
          (EuclideanSpace.single i 1) := by
    rw [scalarChartPartial_apply_core]
    exact scalarChartPartialCore_coeFn g α hO hOc hOs i S
  filter_upwards [ae_all_iff.mpr hr, ae_restrict_mem hO.measurableSet] with y hy hyO
  have hyt := hOs (subset_closure hyO)
  have hx := Chart.symm_toEuclidean_symm_mem_chartAtSource α hyt
  have hbase : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet := hx
  apply metricFlatLinear_injective g _
  apply (chartBasisFamily (I := I) α hbase).ext
  intro i
  rw [chartBasisFamily_apply (I := I) α hbase]
  simp only [metricFlatLinear_apply, scalarChartGradient]
  rw [chartMetricVector_pairing g α hx, hy i]
  exact raw_partial_pairing g α (TensorRSField.scalar0_smooth S.toCcTensor.toSection) i hyt

/-- Geometry-first metric energy bounds and full-sequence convergence for the canonical
local field. Two compact core approximations of the same native H¹ element have
vanishing actual local metric difference. -/
theorem exists_scalarChartGradient_energy_bounds
    (g : SmoothRiemannianMetric I M) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    let J := fun y : Eucl => chartDensity g α (κ y)
    let A := fun y : Eucl => chartGramMatrix g α (κ y)
    let μO : Measure Eucl := volume.restrict O
    let ι := smoothToTensorH1Compl g 0 0
    let β := scalarChartPartial g α hO hOc hOs
    let B := scalarChartPartialCore g α hO hOc hOs
    let V := fun (a : TensorH1Compl g 0 0) (y : Eucl) =>
      scalarChartGradient g α hO hOc hOs a y
    let G := fun (S : SmoothCcTensorH1 g 0 0) (y : Eucl) =>
      gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) (κ y)
    let err := fun S a y => g.inner (κ y) (G S y - V a y) (G S y - V a y) * J y
    ∃ jMax c : ℝ, 0 < jMax ∧ 0 < c ∧
      (∀ y ∈ closure O, 0 < J y ∧ J y ≤ jMax) ∧
      (∀ y ∈ closure O, ∀ z : Idx → ℝ, c * (z ⬝ᵥ z) ≤ z ⬝ᵥ (A y *ᵥ z)) ∧
      (∀ S : SmoothCcTensorH1 g 0 0,
        (fun y => (V (ι S) y : E)) =ᵐ[μO] (fun y => (G S y : E))) ∧
      ∀ a : TensorH1Compl g 0 0,
        AEStronglyMeasurable (fun y => g.inner (κ y) (V a y) (V a y)) μO ∧
        Integrable (fun y => g.inner (κ y) (V a y) (V a y) * J y) μO ∧
        (∫ y, g.inner (κ y) (V a y) (V a y) * J y ∂μO) ≤
          (jMax / c) * ∑ i, ‖β i a‖ ^ 2 ∧
        (∀ S : SmoothCcTensorH1 g 0 0,
          Integrable (err S a) μO ∧
          (∫ y, err S a y ∂μO) ≤ (jMax / c) * ∑ i, ‖B i S - β i a‖ ^ 2) ∧
        (∀ S : ℕ → SmoothCcTensorH1 g 0 0, Tendsto (fun n => ι (S n)) atTop (𝓝 a) →
          Tendsto (fun n => (jMax / c) * ∑ i, ‖B i (S n) - β i a‖ ^ 2) atTop (𝓝 0) ∧
          Tendsto (fun n => ∫ y, err (S n) a y ∂μO) atTop (𝓝 0)) ∧
        (∀ S T : ℕ → SmoothCcTensorH1 g 0 0,
          Tendsto (fun n => ι (S n)) atTop (𝓝 a) →
          Tendsto (fun n => ι (T n)) atTop (𝓝 a) →
          (∀ n, Integrable (fun y => g.inner (κ y) (G (S n) y - G (T n) y)
            (G (S n) y - G (T n) y) * J y) μO) ∧
          Tendsto (fun n => ∫ y, g.inner (κ y) (G (S n) y - G (T n) y)
            (G (S n) y - G (T n) y) * J y ∂μO) atTop (𝓝 0)) := by
  dsimp only
  obtain ⟨j, c, hj, hc, hJ, hA, hall⟩ := exists_chartMetricVector_L2_bounds g α hO hOc hOs
  refine ⟨j, c, hj, hc, hJ, hA, scalarChartGradient_apply_core g α hO hOc hOs, ?_⟩
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let J := fun y : Eucl => chartDensity g α (κ y)
  let D := scalarChartPartial g α hO hOc hOs
  let B := scalarChartPartialCore g α hO hOc hOs
  let V := scalarChartGradient g α hO hOc hOs
  let G := fun (S : SmoothCcTensorH1 g 0 0) (y : Eucl) =>
    gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) (κ y)
  let ι := smoothToTensorH1Compl g 0 0
  have hp (a b : TensorH1Compl g 0 0) :
      Integrable (fun y => g.inner (κ y) (V a y - V b y) (V a y - V b y) * J y)
        (volume.restrict O) ∧
      (∫ y, g.inner (κ y) (V a y - V b y) (V a y - V b y) * J y ∂volume.restrict O) ≤
        (j / c) * ∑ i, ‖D i a - D i b‖ ^ 2 :=
    ⟨(hall (fun i => D i a) (fun i => D i b)).2.2.2.2.2.2.2.1,
      (hall (fun i => D i a) (fun i => D i b)).2.2.2.2.2.2.2.2.1⟩
  have hrec (S : SmoothCcTensorH1 g 0 0) : (fun y => (V (ι S) y : E))
      =ᵐ[volume.restrict O] fun y => (G S y : E) :=
    scalarChartGradient_apply_core g α hO hOc hOs S
  have hnon (F : ∀ y : Eucl, TangentSpace I (κ y)) :
      0 ≤ ∫ y, g.inner (κ y) (F y) (F y) * J y ∂volume.restrict O := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    exact mul_nonneg (metric_inner_self_nonneg g _ _) (hJ y (subset_closure hy)).1.le
  have hcore (S : SmoothCcTensorH1 g 0 0) (a : TensorH1Compl g 0 0) :
      Integrable (fun y => g.inner (κ y) (G S y - V a y) (G S y - V a y) * J y)
        (volume.restrict O) ∧
      (∫ y, g.inner (κ y) (G S y - V a y) (G S y - V a y) * J y ∂volume.restrict O) ≤
        (j / c) * ∑ i, ‖B i S - D i a‖ ^ 2 := by
    have heq : (fun y => g.inner (κ y) (V (ι S) y - V a y) (V (ι S) y - V a y) * J y)
        =ᵐ[volume.restrict O]
          (fun y => g.inner (κ y) (G S y - V a y) (G S y - V a y) * J y) := by
      filter_upwards [hrec S] with y hy
      rw [hy]
    refine ⟨(hp (ι S) a).1.congr heq, ?_⟩
    rw [← integral_congr_ae heq]
    simpa only [D, B, ι, scalarChartPartial_apply_core] using (hp (ι S) a).2
  have hlim {a : TensorH1Compl g 0 0} (S : ℕ → SmoothCcTensorH1 g 0 0)
      (hS : Tendsto (fun n => ι (S n)) atTop (𝓝 a)) (i : Idx) :
      Tendsto (fun n => B i (S n)) atTop (𝓝 (D i a)) := by
    simpa only [D, B, ι, Function.comp_def, scalarChartPartial_apply_core] using
      (D i).continuous.tendsto a |>.comp hS
  intro a
  have ha := hall (fun i => D i a) (fun i => D i a)
  refine ⟨ha.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.2.1, fun S => hcore S a, ?_, ?_⟩
  · intro S hS
    have hb := tendsto_weighted_sq_sub (j / c) (fun n i => B i (S n))
      (fun _ i => D i a) (fun i => D i a) (hlim S hS) (fun _ => tendsto_const_nhds)
    refine ⟨hb, ?_⟩
    exact squeeze_zero (fun n => hnon (fun y => G (S n) y - V a y))
      (fun n => (hcore (S n) a).2) hb
  · intro S T hS hT
    have hst (n : ℕ) :
        Integrable (fun y => g.inner (κ y) (G (S n) y - G (T n) y)
          (G (S n) y - G (T n) y) * J y) (volume.restrict O) ∧
        (∫ y, g.inner (κ y) (G (S n) y - G (T n) y)
          (G (S n) y - G (T n) y) * J y ∂volume.restrict O) ≤
          (j / c) * ∑ i, ‖B i (S n) - B i (T n)‖ ^ 2 := by
      have heq : (fun y => g.inner (κ y) (V (ι (S n)) y - V (ι (T n)) y)
          (V (ι (S n)) y - V (ι (T n)) y) * J y) =ᵐ[volume.restrict O]
          (fun y => g.inner (κ y) (G (S n) y - G (T n) y)
            (G (S n) y - G (T n) y) * J y) := by
        filter_upwards [hrec (S n), hrec (T n)] with y hyS hyT
        rw [hyS, hyT]
      refine ⟨(hp (ι (S n)) (ι (T n))).1.congr heq, ?_⟩
      rw [← integral_congr_ae heq]
      simpa only [D, B, ι, scalarChartPartial_apply_core] using (hp (ι (S n)) (ι (T n))).2
    refine ⟨fun n => (hst n).1, ?_⟩
    exact squeeze_zero (fun n => hnon (fun y => G (S n) y - G (T n) y))
      (fun n => (hst n).2) (tendsto_weighted_sq_sub (j / c) (fun n i => B i (S n))
        (fun n i => B i (T n)) (fun i => D i a) (hlim S hS) (hlim T hT))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
