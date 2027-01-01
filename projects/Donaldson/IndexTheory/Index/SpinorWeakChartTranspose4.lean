import IndexTheory.Index.SpinorDiracH1Bound4
import IndexTheory.Index.HermitianSectionL2Overlap

/-!
Actual Euclidean compact tests, original smooth bundle tests, and the local
first-order transpose equation. No individual weak derivative is assumed.
-/
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
noncomputable section
namespace IndexTheory.Index.Spin4.WeakChartTranspose4
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology

section ModelTests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual base-chart pullback, extended by zero outside its source. -/
def modelTestPullback (a : M) (ψ : E → F) (x : M) : F := by
  classical
  exact if x ∈ (extChartAt I a).source then ψ (extChartAt I a x) else 0

omit [IsManifold I ∞ M] [T2Space M] [NormedSpace ℝ F] in
theorem modelTestPullback_apply (a : M) (ψ : E → F) {x : M}
    (hx : x ∈ (extChartAt I a).source) :
    modelTestPullback (I := I) a ψ x = ψ (extChartAt I a x) := by
  unfold modelTestPullback
  exact ite_eq_left hx

omit [IsManifold I ∞ M] [T2Space M] [NormedSpace ℝ F] in
theorem isCompact_modelTest_supportImage (a : M) {ψ : E → F}
    (hψc : HasCompactSupport ψ) (hψt : tsupport ψ ⊆ (extChartAt I a).target) :
    IsCompact ((extChartAt I a).symm '' tsupport ψ) :=
  hψc.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hψt)

omit [IsManifold I ∞ M] [NormedSpace ℝ F] in
theorem modelTestPullback_tsupport (a : M) {ψ : E → F}
    (hψc : HasCompactSupport ψ) (hψt : tsupport ψ ⊆ (extChartAt I a).target) :
    tsupport (modelTestPullback (I := I) a ψ) ⊆ (extChartAt I a).symm '' tsupport ψ := by
  apply closure_minimal _ (isCompact_modelTest_supportImage a hψc hψt).isClosed
  intro x hx
  by_cases hs : x ∈ (extChartAt I a).source
  · refine ⟨extChartAt I a x, subset_tsupport ψ ?_, (extChartAt I a).left_inv hs⟩
    simpa only [Function.mem_support, modelTestPullback_apply a ψ hs] using hx
  · exact (hx (by unfold modelTestPullback; exact ite_eq_right hs)).elim

theorem modelTestPullback_contMDiff (a : M) {ψ : E → F}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target) :
    ContMDiff I 𝓘(ℝ,F) ∞ (modelTestPullback (I := I) a ψ) := by
  apply contMDiff_of_tsupport
  intro x hx
  obtain ⟨z,hz,rfl⟩ := modelTestPullback_tsupport a hψc hψt hx
  have hs := (extChartAt I a).map_target (hψt hz)
  have hchart := (contMDiffOn_extChartAt (I := I) (n := ∞) (x := a)).contMDiffAt
    ((chartAt H a).open_source.mem_nhds (by simpa only [extChartAt_source] using hs))
  apply (hψ.contMDiff.contMDiffAt.comp _ hchart).congr_of_eventuallyEq
  filter_upwards [(chartAt H a).open_source.mem_nhds
    (by simpa only [extChartAt_source] using hs)] with y hy
  exact modelTestPullback_apply a ψ (by simpa only [extChartAt_source] using hy)

omit [IsManifold I ∞ M] [T2Space M] [NormedSpace ℝ F] in
theorem modelTestPullback_inverseChart (a : M) {ψ : E → F} {z : E}
    (hz : z ∈ (extChartAt I a).target) :
    modelTestPullback (I := I) a ψ ((extChartAt I a).symm z) = ψ z := by
  rw [modelTestPullback_apply a ψ ((extChartAt I a).map_target hz),
    (extChartAt I a).right_inv hz]

omit [T2Space M] in
theorem mvfderiv_modelTestPullback (a : M) {ψ : E → F}
    (hψ : ContDiff ℝ ∞ ψ) {x : M} (hx : x ∈ (extChartAt I a).source)
    (X : TangentSpace I x) :
    mvfderiv I (modelTestPullback (I := I) a ψ) x X =
      fderiv ℝ ψ (extChartAt I a x) (mfderiv I 𝓘(ℝ,E) (extChartAt I a) x X) := by
  have he : modelTestPullback (I := I) a ψ =ᶠ[𝓝 x] ψ ∘ extChartAt I a := by
    filter_upwards [(chartAt H a).open_source.mem_nhds
      (by simpa only [extChartAt_source] using hx)] with y hy
    exact modelTestPullback_apply a ψ (by simpa only [extChartAt_source] using hy)
  have hm : mvfderiv I (modelTestPullback (I := I) a ψ) x =
      mvfderiv I (ψ ∘ extChartAt I a) x := by
    unfold mvfderiv
    rw [he.mfderiv_eq, he.self_of_nhds]
    rfl
  have hf := ((contMDiffOn_extChartAt (I := I) (n := ∞) (x := a)).contMDiffAt
    ((chartAt H a).open_source.mem_nhds (by simpa only [extChartAt_source] using hx))).mdifferentiableAt (by simp)
  have hg := hψ.contMDiff.mdifferentiable (by simp) (extChartAt I a x)
  rw [hm, hg.mvfderiv_comp_apply hf X, mvfderiv_model_apply_eq_fderiv]
  rfl

end ModelTests

section BundleTests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

def bundleTestFunction (a b : M) (ψ : E → F) (x : M) : V x :=
  (trivializationAt F V b).symmL ℝ x (modelTestPullback (I := I) a ψ x)

omit [IsManifold I ∞ M] [T2Space M] [ContMDiffVectorBundle ∞ F V I] in
theorem bundleTestFunction_tsupport (a b : M) (ψ : E → F) :
    tsupport (fun x => ‖bundleTestFunction (V := V) (I := I) a b ψ x‖) ⊆
      tsupport (modelTestPullback (I := I) a ψ) := by
  apply closure_mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support, not_not] at hx ⊢
  simp only [bundleTestFunction, hx, map_zero, norm_zero]

theorem bundleTestFunction_contMDiff (a b : M) {ψ : E → F}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet) :
    ContMDiff I (I.prod 𝓘(ℝ,F)) ∞ (fun x =>
      (⟨x,bundleTestFunction (V := V) (I := I) a b ψ x⟩ : TotalSpace F V)) := by
  have hu := modelTestPullback_contMDiff a hψ hψc hψt
  have hs := (modelTestPullback_tsupport a hψc hψt).trans hψb
  intro x
  by_cases hx : x ∈ tsupport (modelTestPullback (I := I) a ψ)
  · apply ((trivializationAt F V b).contMDiffAt_section_iff (hs hx)).mpr
    apply hu.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(trivializationAt F V b).open_baseSet.mem_nhds (hs hx)] with y hy
    simp only [bundleTestFunction]
    simpa only [(trivializationAt F V b).continuousLinearMapAt_apply_of_mem (R := ℝ) hy] using
      (trivializationAt F V b).continuousLinearMapAt_symmL (R := ℝ) hy
        (modelTestPullback (I := I) a ψ y)
  · apply (0 : ContMDiffSection I F ∞ V).contMDiff.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    congr 1
    simp only [bundleTestFunction, hy, Pi.zero_apply, map_zero]
    rfl

/-- A genuine original smooth section constructed from a compactly supported
Euclidean test; its support hypotheses are local chart membership only. -/
def bundleTest (a b : M) (ψ : E → F) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet) :
    ContMDiffSection I F ∞ V :=
  ⟨bundleTestFunction a b ψ, bundleTestFunction_contMDiff a b hψ hψc hψt hψb⟩

theorem bundleTest_tsupport (a b : M) (ψ : E → F) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet) :
    tsupport (fun x => ‖bundleTest (V := V) (I := I) a b ψ hψ hψc hψt hψb x‖) ⊆
      (extChartAt I a).symm '' tsupport ψ :=
  (bundleTestFunction_tsupport a b ψ).trans (modelTestPullback_tsupport a hψc hψt)

theorem bundleTest_coordinates (a b : M) (ψ : E → F) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet)
    {x : M} (hx : x ∈ (trivializationAt F V b).baseSet) :
    (trivializationAt F V b ⟨x,bundleTest (V := V) (I := I) a b ψ hψ hψc hψt hψb x⟩).2 =
      modelTestPullback (I := I) a ψ x := by
  change (trivializationAt F V b ⟨x,(trivializationAt F V b).symmL ℝ x
    (modelTestPullback (I := I) a ψ x)⟩).2 = _
  simpa only [(trivializationAt F V b).continuousLinearMapAt_apply_of_mem (R := ℝ) hx] using
    (trivializationAt F V b).continuousLinearMapAt_symmL (R := ℝ) hx
      (modelTestPullback (I := I) a ψ x)

end BundleTests

section CompletedPairing
open MeasureTheory Set Filter Topology Bundle Manifold Function
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual complex Bochner integration against the local Riemannian measure
is the weighted integral on the original extended-chart target. -/
private theorem integral_chartLocalMeasure_complex_ae
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (h : M → ℂ)
    (hh_meas : AEStronglyMeasurable h (chartLocalMeasure (I := I) g x₀)) :
    ∫ x, h x ∂(chartLocalMeasure (I := I) g x₀)
      = ∫ y in (extChartAt I x₀).target,
          (chartDensity g x₀ ((extChartAt I x₀).symm y) : ℂ) *
            h ((extChartAt I x₀).symm y)
          ∂(modelHaar (E := E)) := by
  have htarget_meas : MeasurableSet (extChartAt I x₀).target :=
    measurableSet_extChartAt_target (I := I) x₀
  set μ₀ : MeasureTheory.Measure E :=
    (modelHaar (E := E)).restrict (extChartAt I x₀).target with hμ₀
  set w : E → ℝ≥0∞ :=
    fun y => ENNReal.ofReal
      (chartDensity g x₀ ((extChartAt I x₀).symm y)) with hw
  set μ₁ : MeasureTheory.Measure E := μ₀.withDensity w with hμ₁
  have h_unfold :
      chartLocalMeasure (I := I) g x₀ =
        MeasureTheory.Measure.map (extChartAt I x₀).symm μ₁ := rfl
  have hh_map : AEStronglyMeasurable h
      (MeasureTheory.Measure.map (extChartAt I x₀).symm μ₁) := by
    rw [← h_unfold]
    exact hh_meas
  rw [h_unfold]
  have haem_symm : AEMeasurable ((extChartAt I x₀).symm) μ₁ := by
    have haem_base : AEMeasurable ((extChartAt I x₀).symm) μ₀ :=
      aemeasurable_extChartAt_symm_restrict_target (I := I) (E := E) x₀
    have hac : μ₁ ≪ μ₀ := by
      simpa [hμ₁] using MeasureTheory.withDensity_absolutelyContinuous (μ := μ₀) w
    exact haem_base.mono_ac hac
  have h_integral_map :
      ∫ x, h x ∂(MeasureTheory.Measure.map (extChartAt I x₀).symm μ₁)
        = ∫ y, h ((extChartAt I x₀).symm y) ∂μ₁ := by
    exact MeasureTheory.integral_map haem_symm hh_map
  rw [h_integral_map]
  have hwd_aem : AEMeasurable w μ₀ :=
    aemeasurable_chartDensity_symm_pullback (I := I) g x₀
  have hw_lt_top : ∀ᵐ y ∂μ₀, w y < (⊤ : ℝ≥0∞) := by
    refine Filter.Eventually.of_forall (fun y => ?_)
    simp [hw]
  have h_withDensity :
      ∫ y, h ((extChartAt I x₀).symm y) ∂μ₁
        = ∫ y, (w y).toReal • h ((extChartAt I x₀).symm y) ∂μ₀ := by
    simpa [hμ₁] using
      integral_withDensity_eq_integral_toReal_smul₀ (μ := μ₀)
        (f := w) hwd_aem hw_lt_top
        (g := fun y : E => h ((extChartAt I x₀).symm y))
  rw [h_withDensity]
  have hw_toReal : ∀ y ∈ (extChartAt I x₀).target,
      (w y).toReal = chartDensity g x₀ ((extChartAt I x₀).symm y) := by
    intro y hy
    have hsource : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
      have := (extChartAt I x₀).map_target hy
      rw [extChartAt_source_eq_chartAt_source (I := I)] at this
      exact this
    have hbase : (extChartAt I x₀).symm y ∈
        (trivializationAt E (TangentSpace I) x₀).baseSet := hsource
    have hpos : 0 < chartDensity g x₀ ((extChartAt I x₀).symm y) :=
      chartDensity_pos (I := I) g x₀ hbase
    change (ENNReal.ofReal (chartDensity g x₀ ((extChartAt I x₀).symm y))).toReal
        = chartDensity g x₀ ((extChartAt I x₀).symm y)
    exact ENNReal.toReal_ofReal hpos.le
  have h_restrict :
      ∫ y, (w y).toReal • h ((extChartAt I x₀).symm y) ∂μ₀
        = ∫ y in (extChartAt I x₀).target,
            (w y).toReal • h ((extChartAt I x₀).symm y)
          ∂(modelHaar (E := E)) := by
    simp [hμ₀]
  rw [h_restrict]
  refine setIntegral_congr_fun htarget_meas (fun y hy => ?_)
  rw [hw_toReal y hy, RCLike.real_smul_eq_coe_mul]
  rfl


/-- A supported measurable complex function has the genuine density-weighted
chart integral for the original Riemannian volume. Generic Bochner map and
density identities apply even without a separate integrability premise. -/
private theorem integral_eq_integral_chartDensity_complex_of_support_in_chart
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (a : M) {f : M → ℂ}
    (hf : Measurable f)
    (hsupp : ∀ x, x ∉ (chartAt H a).source → f x = 0) :
    ∫ x, f x ∂(riemannianVolumeMeasure I M g) =
      ∫ y in (extChartAt I a).target,
        (chartDensity g a ((extChartAt I a).symm y) : ℂ) * f ((extChartAt I a).symm y)
        ∂(modelHaar (E := E)) := by
  calc
    _ = ∫ x in (chartAt H a).source, f x ∂(riemannianVolumeMeasure I M g) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
    _ = ∫ x in (chartAt H a).source, f x ∂(chartLocalMeasure (I := I) g a) := by
      rw [volume_restrict_eq (I := I) g a]
    _ = ∫ x, f x ∂(chartLocalMeasure (I := I) g a) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hsupp
    _ = _ := integral_chartLocalMeasure_complex_ae g a f hf.aestronglyMeasurable


open HermitianSectionL2 HermitianSectionLocalL2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [SecondCountableTopology F] [CompleteSpace F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [UnitaryAtlas F V]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

/-- Pairing an original completed L2 section against a smooth test supported
in both selected charts is the genuine density-weighted chart integral.
Measurability of the actual chosen Lp representative is proved, not assumed. -/
theorem inner_smoothEmbedding_completed_eq_chartIntegral
    (g : SmoothRiemannianMetric I M) (a b : M)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (hsa : ∀ x, x ∉ (chartAt H a).source →
      toSection I (riemannianVolumeMeasure I M g) s x = 0)
    (hsb : ∀ x, x ∉ (trivializationAt F V b).baseSet →
      toSection I (riemannianVolumeMeasure I M g) s x = 0) :
    inner ℂ (smoothEmbedding I (riemannianVolumeMeasure I M g) s) u =
      ∫ y in (extChartAt I a).target,
        (chartDensity g a ((extChartAt I a).symm y) : ℂ) *
          inner ℂ
            (coordinates I (riemannianVolumeMeasure I M g) b s ((extChartAt I a).symm y))
            ((localL2 I (riemannianVolumeMeasure I M g) b u) ((extChartAt I a).symm y))
        ∂(modelHaar (E := E)) := by
  let μ := riemannianVolumeMeasure I M g
  have hm : Measurable (fun x => inner ℂ (coordinates I μ b s x) (localL2 I μ b u x)) :=
    (coordinates_measurable I μ b s).inner (Lp.stronglyMeasurable (localL2 I μ b u)).measurable
  calc
    _ = inner ℂ (smoothCoordinates I μ b s) (localL2 I μ b u) :=
      inner_localL2_of_supported I μ b u s hsb
    _ = ∫ x, inner ℂ (coordinates I μ b s x) (localL2 I μ b u x) ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(coordinates_memLp I μ b s).coeFn_toLp] with x hx
      change inner ℂ (((coordinates_memLp I μ b s).toLp _) x) (localL2 I μ b u x) = _
      rw [hx]
    _ = _ := integral_eq_integral_chartDensity_complex_of_support_in_chart g a hm (by
      intro x hx
      have hz : toSection I μ s x = 0 := hsa x hx
      simp only [coordinates, hz, map_zero, inner_zero_left])


end CompletedPairing

section ChiralTests
open MeasureTheory DifferentialGeometry.Integral.Measure WeakDirac4
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- This is the original negative smooth bundle test, with a genuinely
compact Euclidean input and only chart-support hypotheses. -/
def negativeChartTest (a b : M) (ψ : E4 → negativeSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b)) :
    NegativeSmoothL2 C g := bundleTest a b ψ hψ hψc hψt hψb

omit [I.Boundaryless] in
set_option backward.isDefEq.respectTransparency false in
theorem negativeChartTest_coordinates (a b : M) (ψ : E4 → negativeSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b)) (x : M) :
    coordinates I (riemannianVolumeMeasure I M g) b
      (negativeChartTest g a b ψ hψ hψc hψt hψb) x = modelTestPullback (I := I) a ψ x := by
  by_cases hx : x ∈ C.baseSet (C.indexAt b)
  · rw [coordinates, (trivializationAt negativeSpinors C.negativeCore.Fiber b).coe_linearMapAt_of_mem
      (R := ℂ) hx]
    exact bundleTest_coordinates a b ψ hψ hψc hψt hψb hx
  · have hz : modelTestPullback (I := I) a ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hx (hψb (modelTestPullback_tsupport a hψc hψt hs)))
    change (trivializationAt negativeSpinors C.negativeCore.Fiber b).linearMapAt ℂ x
      ((trivializationAt negativeSpinors C.negativeCore.Fiber b).symmL ℝ x
        (modelTestPullback (I := I) a ψ x)) = _
    rw [hz, map_zero, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- On the overlap, the test operator is the genuine first-order coordinate
Dirac expression: the derivative of the Euclidean test plus actual A. -/
theorem negativeChartTest_dirac_local (a b : M) (ψ : E4 → negativeSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {x : M} (hxa : x ∈ (extChartAt I a).source) (hxb : x ∈ C.baseSet (C.indexAt b)) :
    coordinates I (riemannianVolumeMeasure I M g) b
      (negativeTestOperator A g q hmatch R (negativeChartTest g a b ψ hψ hψc hψt hψb)) x =
      ∑ r : Fin 4, chiralSymbolMinus (EuclideanSpace.single r 1)
        (fderiv ℝ ψ (extChartAt I a x)
          (mfderiv I 𝓘(ℝ,E4) (extChartAt I a) x
            (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))) +
          A.negativeForm (C.indexAt b) x
            (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))
            (ψ (extChartAt I a x))) := by
  let t := toSection I (riemannianVolumeMeasure I M g) (negativeChartTest g a b ψ hψ hψc hψt hψb)
  have he : coreChartCoordinates C.negativeRealCore (C.indexAt b) t =ᶠ[𝓝 x]
      modelTestPullback (I := I) a ψ := by
    filter_upwards [(C.isOpen_baseSet (C.indexAt b)).mem_nhds hxb] with y hy
    exact bundleTest_coordinates (V := C.negativeCore.Fiber) a b ψ hψ hψc hψt hψb hy
  have hd : mvfderiv I (coreChartCoordinates C.negativeRealCore (C.indexAt b) t) x =
      mvfderiv I (modelTestPullback (I := I) a ψ) x := by
    unfold mvfderiv
    rw [he.mfderiv_eq,he.self_of_nhds]
    rfl
  rw [coordinates, (trivializationAt positiveSpinors C.positiveCore.Fiber b).coe_linearMapAt_of_mem
    (R := ℂ) hxb]
  change (C.positiveCore.localTriv (C.indexAt b) ⟨x,bundleDiracMinus A g q t x⟩).2 = _
  rw [bundleDiracMinus_localFormula A g q hmatch t.mdifferentiableAt (C.indexAt b) hxb,
    hd, he.self_of_nhds, modelTestPullback_apply a ψ hxa]
  apply Finset.sum_congr rfl
  intro r _
  rw [mvfderiv_modelTestPullback a hψ hxa]

set_option backward.isDefEq.respectTransparency false in
theorem negativeChartTest_dirac_on_target (a b : M) (ψ : E4 → negativeSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {y : E4} (hy : y ∈ (extChartAt I a).target) :
    coordinates I (riemannianVolumeMeasure I M g) b
      (negativeTestOperator A g q hmatch R (negativeChartTest g a b ψ hψ hψc hψt hψb))
      ((extChartAt I a).symm y) =
      ∑ r : Fin 4, chiralSymbolMinus (EuclideanSpace.single r 1)
        (fderiv ℝ ψ y
          (mfderiv I 𝓘(ℝ,E4) (extChartAt I a) ((extChartAt I a).symm y)
            (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
              (EuclideanSpace.single r 1))) +
          A.negativeForm (C.indexAt b) ((extChartAt I a).symm y)
            (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
              (EuclideanSpace.single r 1)) (ψ y)) := by
  by_cases hb : (extChartAt I a).symm y ∈ C.baseSet (C.indexAt b)
  · simpa only [(extChartAt I a).right_inv hy] using
      negativeChartTest_dirac_local A g q hmatch R a b ψ hψ hψc hψt hψb
        ((extChartAt I a).map_target hy) hb
  · have hn : y ∉ tsupport ψ := fun hs => hb (hψb ⟨y,hs,rfl⟩)
    rw [coordinates,
      (trivializationAt positiveSpinors C.positiveCore.Fiber b).linearMapAt_def_of_notMem
        (R := ℂ) hb, LinearMap.zero_apply, fderiv_of_notMem_tsupport ℝ hn,
      image_eq_zero_of_notMem_tsupport hn]
    simp only [zero_apply, map_zero, add_zero, Finset.sum_const_zero]

set_option backward.isDefEq.respectTransparency false in
/-- An original completed transpose-graph pair obeys the actual weighted
chart transpose identity for every constructed compact Euclidean test. -/
theorem plusTransposeGraph_chartTest (a b : M) (ψ : E4 → negativeSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {u : PositiveL2Space C g} {v : NegativeL2Space C g}
    (huv : (u,v) ∈ plusTransposeGraph A g q hmatch R) :
    ∫ y in (extChartAt I a).target,
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ
        (coordinates I (riemannianVolumeMeasure I M g) b
          (negativeTestOperator A g q hmatch R (negativeChartTest g a b ψ hψ hψc hψt hψb))
          ((extChartAt I a).symm y))
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y))
      ∂modelHaar (E := E4) =
    ∫ y in (extChartAt I a).target,
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ (ψ y)
        (localL2 I (riemannianVolumeMeasure I M g) b v ((extChartAt I a).symm y))
      ∂modelHaar (E := E4) := by
  let μ := riemannianVolumeMeasure I M g
  let t := negativeChartTest g a b ψ hψ hψc hψt hψb
  have hts : tsupport (fun x => ‖toSection I μ t x‖) ⊆
      (extChartAt I a).symm '' tsupport ψ := bundleTest_tsupport a b ψ hψ hψc hψt hψb
  have hta : tsupport (fun x => ‖toSection I μ t x‖) ⊆ (chartAt H a).source := by
    rintro x hx
    obtain ⟨z,hz,rfl⟩ := hts hx
    simpa only [extChartAt_source] using (extChartAt I a).map_target (hψt hz)
  have htb := hts.trans hψb
  have hDa : ∀ x, x ∉ (chartAt H a).source →
      toSection I μ (negativeTestOperator A g q hmatch R t) x = 0 := by
    intro x hx
    exact bundleDiracMinus_eq_zero_of_notMem_tsupport A g q (toSection I μ t)
      (fun hs => hx (hta hs))
  have hDb : ∀ x, x ∉ (trivializationAt positiveSpinors C.positiveCore.Fiber b).baseSet →
      toSection I μ (negativeTestOperator A g q hmatch R t) x = 0 := by
    intro x hx
    exact bundleDiracMinus_eq_zero_of_notMem_tsupport A g q (toSection I μ t)
      (fun hs => hx (htb hs))
  have hza : ∀ x, x ∉ (chartAt H a).source → toSection I μ t x = 0 := by
    intro x hx
    exact norm_eq_zero.mp (image_eq_zero_of_notMem_tsupport (f := fun y => ‖toSection I μ t y‖) (fun hs => hx (hta hs)))
  have hzb : ∀ x, x ∉ (trivializationAt negativeSpinors C.negativeCore.Fiber b).baseSet →
      toSection I μ t x = 0 := by
    intro x hx
    exact norm_eq_zero.mp (image_eq_zero_of_notMem_tsupport (f := fun y => ‖toSection I μ t y‖) (fun hs => hx (htb hs)))
  have h := (mem_plusTransposeGraph A g q hmatch R u v).mp huv t
  change inner ℂ (smoothEmbedding I μ (negativeTestOperator A g q hmatch R t)) u =
    inner ℂ (smoothEmbedding I μ t) v at h
  rw [inner_smoothEmbedding_completed_eq_chartIntegral g a b _ u hDa hDb,
    inner_smoothEmbedding_completed_eq_chartIntegral g a b _ v hza hzb] at h
  refine h.trans ?_
  apply setIntegral_congr_fun (measurableSet_extChartAt_target a)
  intro y hy
  dsimp only [t]
  rw [negativeChartTest_coordinates, modelTestPullback_inverseChart a hy]


/-- The actual local negative Dirac differential expression in a base chart.
The direction vectors and zeroth-order coefficients come from the supplied
original coframe and connection; there are no independently chosen matrices. -/
def negativeChartExpression (a b : M) (ψ : E4 → negativeSpinors) (y : E4) : positiveSpinors :=
  ∑ r : Fin 4, chiralSymbolMinus (EuclideanSpace.single r 1)
    (fderiv ℝ ψ y
      (mfderiv I 𝓘(ℝ,E4) (extChartAt I a) ((extChartAt I a).symm y)
        (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1))) +
      A.negativeForm (C.indexAt b) ((extChartAt I a).symm y)
        (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1)) (ψ y))

/-- The original transpose graph gives an actual weighted first-order test
equation on every base chart, for completed original L² coordinates. -/
theorem plusTransposeGraph_weighted_chartEquation (a b : M) (ψ : E4 → negativeSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {u : PositiveL2Space C g} {v : NegativeL2Space C g}
    (huv : (u,v) ∈ plusTransposeGraph A g q hmatch R) :
    ∫ y in (extChartAt I a).target,
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ
        (negativeChartExpression A g q a b ψ y)
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y))
      ∂modelHaar (E := E4) =
    ∫ y in (extChartAt I a).target,
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ (ψ y)
        (localL2 I (riemannianVolumeMeasure I M g) b v ((extChartAt I a).symm y))
      ∂modelHaar (E := E4) := by
  have he := plusTransposeGraph_chartTest A g q hmatch R a b ψ hψ hψc hψt hψb huv
  refine Eq.trans ?_ he
  apply setIntegral_congr_fun (measurableSet_extChartAt_target a)
  intro y hy
  dsimp only
  rw [negativeChartTest_dirac_on_target A g q hmatch R a b ψ hψ hψc hψt hψb hy]
  rfl

/-- This is the original positive smooth bundle test, with a genuinely
compact Euclidean input and only chart-support hypotheses. -/
def positiveChartTest (a b : M) (ψ : E4 → positiveSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b)) :
    PositiveSmoothL2 C g := bundleTest a b ψ hψ hψc hψt hψb

omit [I.Boundaryless] in
set_option backward.isDefEq.respectTransparency false in
theorem positiveChartTest_coordinates (a b : M) (ψ : E4 → positiveSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b)) (x : M) :
    coordinates I (riemannianVolumeMeasure I M g) b
      (positiveChartTest g a b ψ hψ hψc hψt hψb) x = modelTestPullback (I := I) a ψ x := by
  by_cases hx : x ∈ C.baseSet (C.indexAt b)
  · rw [coordinates, (trivializationAt positiveSpinors C.positiveCore.Fiber b).coe_linearMapAt_of_mem
      (R := ℂ) hx]
    exact bundleTest_coordinates a b ψ hψ hψc hψt hψb hx
  · have hz : modelTestPullback (I := I) a ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hx (hψb (modelTestPullback_tsupport a hψc hψt hs)))
    change (trivializationAt positiveSpinors C.positiveCore.Fiber b).linearMapAt ℂ x
      ((trivializationAt positiveSpinors C.positiveCore.Fiber b).symmL ℝ x
        (modelTestPullback (I := I) a ψ x)) = _
    rw [hz, map_zero, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- On the overlap, the test operator is the genuine first-order coordinate
Dirac expression: the derivative of the Euclidean test plus actual A. -/
theorem positiveChartTest_dirac_local (a b : M) (ψ : E4 → positiveSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {x : M} (hxa : x ∈ (extChartAt I a).source) (hxb : x ∈ C.baseSet (C.indexAt b)) :
    coordinates I (riemannianVolumeMeasure I M g) b
      (positiveTestOperator A g q hmatch R (positiveChartTest g a b ψ hψ hψc hψt hψb)) x =
      ∑ r : Fin 4, chiralSymbolPlus (EuclideanSpace.single r 1)
        (fderiv ℝ ψ (extChartAt I a x)
          (mfderiv I 𝓘(ℝ,E4) (extChartAt I a) x
            (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))) +
          A.positiveForm (C.indexAt b) x
            (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))
            (ψ (extChartAt I a x))) := by
  let t := toSection I (riemannianVolumeMeasure I M g) (positiveChartTest g a b ψ hψ hψc hψt hψb)
  have he : coreChartCoordinates C.positiveRealCore (C.indexAt b) t =ᶠ[𝓝 x]
      modelTestPullback (I := I) a ψ := by
    filter_upwards [(C.isOpen_baseSet (C.indexAt b)).mem_nhds hxb] with y hy
    exact bundleTest_coordinates (V := C.positiveCore.Fiber) a b ψ hψ hψc hψt hψb hy
  have hd : mvfderiv I (coreChartCoordinates C.positiveRealCore (C.indexAt b) t) x =
      mvfderiv I (modelTestPullback (I := I) a ψ) x := by
    unfold mvfderiv
    rw [he.mfderiv_eq,he.self_of_nhds]
    rfl
  rw [coordinates, (trivializationAt negativeSpinors C.negativeCore.Fiber b).coe_linearMapAt_of_mem
    (R := ℂ) hxb]
  change (C.negativeCore.localTriv (C.indexAt b) ⟨x,bundleDiracPlus A g q t x⟩).2 = _
  rw [bundleDiracPlus_localFormula A g q hmatch t.mdifferentiableAt (C.indexAt b) hxb,
    hd, he.self_of_nhds, modelTestPullback_apply a ψ hxa]
  apply Finset.sum_congr rfl
  intro r _
  rw [mvfderiv_modelTestPullback a hψ hxa]

set_option backward.isDefEq.respectTransparency false in
theorem positiveChartTest_dirac_on_target (a b : M) (ψ : E4 → positiveSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {y : E4} (hy : y ∈ (extChartAt I a).target) :
    coordinates I (riemannianVolumeMeasure I M g) b
      (positiveTestOperator A g q hmatch R (positiveChartTest g a b ψ hψ hψc hψt hψb))
      ((extChartAt I a).symm y) =
      ∑ r : Fin 4, chiralSymbolPlus (EuclideanSpace.single r 1)
        (fderiv ℝ ψ y
          (mfderiv I 𝓘(ℝ,E4) (extChartAt I a) ((extChartAt I a).symm y)
            (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
              (EuclideanSpace.single r 1))) +
          A.positiveForm (C.indexAt b) ((extChartAt I a).symm y)
            (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
              (EuclideanSpace.single r 1)) (ψ y)) := by
  by_cases hb : (extChartAt I a).symm y ∈ C.baseSet (C.indexAt b)
  · simpa only [(extChartAt I a).right_inv hy] using
      positiveChartTest_dirac_local A g q hmatch R a b ψ hψ hψc hψt hψb
        ((extChartAt I a).map_target hy) hb
  · have hn : y ∉ tsupport ψ := fun hs => hb (hψb ⟨y,hs,rfl⟩)
    rw [coordinates,
      (trivializationAt negativeSpinors C.negativeCore.Fiber b).linearMapAt_def_of_notMem
        (R := ℂ) hb, LinearMap.zero_apply, fderiv_of_notMem_tsupport ℝ hn,
      image_eq_zero_of_notMem_tsupport hn]
    simp only [zero_apply, map_zero, add_zero, Finset.sum_const_zero]

set_option backward.isDefEq.respectTransparency false in
/-- An original completed transpose-graph pair obeys the actual weighted
chart transpose identity for every constructed compact Euclidean test. -/
theorem minusTransposeGraph_chartTest (a b : M) (ψ : E4 → positiveSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {u : NegativeL2Space C g} {v : PositiveL2Space C g}
    (huv : (u,v) ∈ minusTransposeGraph A g q hmatch R) :
    ∫ y in (extChartAt I a).target,
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ
        (coordinates I (riemannianVolumeMeasure I M g) b
          (positiveTestOperator A g q hmatch R (positiveChartTest g a b ψ hψ hψc hψt hψb))
          ((extChartAt I a).symm y))
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y))
      ∂modelHaar (E := E4) =
    ∫ y in (extChartAt I a).target,
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ (ψ y)
        (localL2 I (riemannianVolumeMeasure I M g) b v ((extChartAt I a).symm y))
      ∂modelHaar (E := E4) := by
  let μ := riemannianVolumeMeasure I M g
  let t := positiveChartTest g a b ψ hψ hψc hψt hψb
  have hts : tsupport (fun x => ‖toSection I μ t x‖) ⊆
      (extChartAt I a).symm '' tsupport ψ := bundleTest_tsupport a b ψ hψ hψc hψt hψb
  have hta : tsupport (fun x => ‖toSection I μ t x‖) ⊆ (chartAt H a).source := by
    rintro x hx
    obtain ⟨z,hz,rfl⟩ := hts hx
    simpa only [extChartAt_source] using (extChartAt I a).map_target (hψt hz)
  have htb := hts.trans hψb
  have hDa : ∀ x, x ∉ (chartAt H a).source →
      toSection I μ (positiveTestOperator A g q hmatch R t) x = 0 := by
    intro x hx
    exact bundleDiracPlus_eq_zero_of_notMem_tsupport A g q (toSection I μ t)
      (fun hs => hx (hta hs))
  have hDb : ∀ x, x ∉ (trivializationAt negativeSpinors C.negativeCore.Fiber b).baseSet →
      toSection I μ (positiveTestOperator A g q hmatch R t) x = 0 := by
    intro x hx
    exact bundleDiracPlus_eq_zero_of_notMem_tsupport A g q (toSection I μ t)
      (fun hs => hx (htb hs))
  have hza : ∀ x, x ∉ (chartAt H a).source → toSection I μ t x = 0 := by
    intro x hx
    exact norm_eq_zero.mp (image_eq_zero_of_notMem_tsupport (f := fun y => ‖toSection I μ t y‖) (fun hs => hx (hta hs)))
  have hzb : ∀ x, x ∉ (trivializationAt positiveSpinors C.positiveCore.Fiber b).baseSet →
      toSection I μ t x = 0 := by
    intro x hx
    exact norm_eq_zero.mp (image_eq_zero_of_notMem_tsupport (f := fun y => ‖toSection I μ t y‖) (fun hs => hx (htb hs)))
  have h := (mem_minusTransposeGraph A g q hmatch R u v).mp huv t
  change inner ℂ (smoothEmbedding I μ (positiveTestOperator A g q hmatch R t)) u =
    inner ℂ (smoothEmbedding I μ t) v at h
  rw [inner_smoothEmbedding_completed_eq_chartIntegral g a b _ u hDa hDb,
    inner_smoothEmbedding_completed_eq_chartIntegral g a b _ v hza hzb] at h
  refine h.trans ?_
  apply setIntegral_congr_fun (measurableSet_extChartAt_target a)
  intro y hy
  dsimp only [t]
  rw [positiveChartTest_coordinates, modelTestPullback_inverseChart a hy]


/-- The actual local positive Dirac differential expression in a base chart.
The direction vectors and zeroth-order coefficients come from the supplied
original coframe and connection; there are no independently chosen matrices. -/
def positiveChartExpression (a b : M) (ψ : E4 → positiveSpinors) (y : E4) : negativeSpinors :=
  ∑ r : Fin 4, chiralSymbolPlus (EuclideanSpace.single r 1)
    (fderiv ℝ ψ y
      (mfderiv I 𝓘(ℝ,E4) (extChartAt I a) ((extChartAt I a).symm y)
        (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1))) +
      A.positiveForm (C.indexAt b) ((extChartAt I a).symm y)
        (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1)) (ψ y))

/-- The original transpose graph gives an actual weighted first-order test
equation on every base chart, for completed original L² coordinates. -/
theorem minusTransposeGraph_weighted_chartEquation (a b : M) (ψ : E4 → positiveSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {u : NegativeL2Space C g} {v : PositiveL2Space C g}
    (huv : (u,v) ∈ minusTransposeGraph A g q hmatch R) :
    ∫ y in (extChartAt I a).target,
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ
        (positiveChartExpression A g q a b ψ y)
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y))
      ∂modelHaar (E := E4) =
    ∫ y in (extChartAt I a).target,
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ (ψ y)
        (localL2 I (riemannianVolumeMeasure I M g) b v ((extChartAt I a).symm y))
      ∂modelHaar (E := E4) := by
  have he := minusTransposeGraph_chartTest A g q hmatch R a b ψ hψ hψc hψt hψb huv
  refine Eq.trans ?_ he
  apply setIntegral_congr_fun (measurableSet_extChartAt_target a)
  intro y hy
  dsimp only
  rw [positiveChartTest_dirac_on_target A g q hmatch R a b ψ hψ hψc hψt hψb hy]
  rfl


omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
/-- The cutoff term is the actual principal symbol evaluated on the derivative
of the scalar cutoff; it is retained explicitly in the local test expression. -/
theorem negativeChartExpression_cutoff (a b : M) {η : E4 → ℂ}
    {ψ : E4 → negativeSpinors} {y : E4} (hη : DifferentiableAt ℝ η y)
    (hψ : DifferentiableAt ℝ ψ y) :
    negativeChartExpression A g q a b (fun z => η z • ψ z) y =
      η y • negativeChartExpression A g q a b ψ y +
      ∑ r : Fin 4, chiralSymbolMinus (EuclideanSpace.single r 1)
        (fderiv ℝ η y
          (mfderiv I 𝓘(ℝ,E4) (extChartAt I a) ((extChartAt I a).symm y)
            (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
              (EuclideanSpace.single r 1))) • ψ y) := by
  have hm (i : ι) (x : M) (X : TangentSpace I x) (c : ℂ) (v : negativeSpinors) :
      A.negativeForm i x X (c • v) = c • A.negativeForm i x X v := by
    change negativeActionMatrixCLM (A.matrixForm i x X) (c • v) =
      c • negativeActionMatrixCLM (A.matrixForm i x X) v
    exact map_smul _ _ _
  unfold negativeChartExpression
  rw [fderiv_fun_smul hη hψ, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hm, map_smul]
  rw [add_right_comm, ← smul_add, map_add, map_smul, map_smul]

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
/-- The cutoff term is the actual principal symbol evaluated on the derivative
of the scalar cutoff; it is retained explicitly in the local test expression. -/
theorem positiveChartExpression_cutoff (a b : M) {η : E4 → ℂ}
    {ψ : E4 → positiveSpinors} {y : E4} (hη : DifferentiableAt ℝ η y)
    (hψ : DifferentiableAt ℝ ψ y) :
    positiveChartExpression A g q a b (fun z => η z • ψ z) y =
      η y • positiveChartExpression A g q a b ψ y +
      ∑ r : Fin 4, chiralSymbolPlus (EuclideanSpace.single r 1)
        (fderiv ℝ η y
          (mfderiv I 𝓘(ℝ,E4) (extChartAt I a) ((extChartAt I a).symm y)
            (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
              (EuclideanSpace.single r 1))) • ψ y) := by
  have hm (i : ι) (x : M) (X : TangentSpace I x) (c : ℂ) (v : positiveSpinors) :
      A.positiveForm i x X (c • v) = c • A.positiveForm i x X v := by
    change positiveActionMatrixCLM (A.matrixForm i x X) (c • v) =
      c • positiveActionMatrixCLM (A.matrixForm i x X) v
    exact map_smul _ _ _
  unfold positiveChartExpression
  rw [fderiv_fun_smul hη hψ, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hm, map_smul]
  rw [add_right_comm, ← smul_add, map_add, map_smul, map_smul]

end ChiralTests
end IndexTheory.Index.Spin4.WeakChartTranspose4
