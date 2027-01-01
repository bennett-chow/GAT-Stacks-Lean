import IndexTheory.Index.HermitianSectionChartReconstruction
import IndexTheory.Index.HermitianSectionScalarMultiplier

/-!
# Original L2 recovery from one actual cutoff chart

A reverse estimate compares the original localized section with its actual
Euclidean chart class. It is extended by density on the original completion.
No inverse onto all measurable bundle sections is postulated.
-/
noncomputable section
namespace IndexTheory.Index.LocalizedReconstruction
open Bundle Filter Function MeasureTheory Set
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionChartL2
open HermitianSectionChartReconstruction HermitianScalarMultiplier
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- One constant controls every ORIGINAL localized smooth section by its
actual cutoff coordinate norm. -/
theorem exists_smoothMultiplier_norm_le_chart
    (g : SmoothRiemannianMetric I M) (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      ‖smoothMultiplier I (riemannianVolumeMeasure I M g) hη s‖ ≤
        C * ‖smoothChartL2 I g a b hη hηa hηb s‖ := by
  obtain ⟨C,hC,hbound⟩ := exists_eLpNorm_le_pushed (F := F) I g a
    (isClosed_tsupport η).isCompact hηa
  refine ⟨C,hC,?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let u := cutoffCoordinates I b η (toSection I μ s)
  have hu : ContMDiff I 𝓘(ℝ,F) ∞ u := contMDiff_cutoffCoordinates I b hη hηb (toSection I μ s)
  have heq : (fun x => ‖toSection I μ (smoothMultiplier I μ hη s) x‖) = fun x => ‖u x‖ := by
    funext x
    rw [smoothMultiplier_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul, RCLike.norm_ofReal]
    change |η x| * ‖toSection I μ s x‖ = ‖η x • (trivializationAt F V b).linearMapAt ℂ x (toSection I μ s x)‖
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hx : η x = 0
    · simp only [hx, abs_zero, zero_mul]
    · have hxb := hηb (subset_tsupport η hx)
      rw [(trivializationAt F V b).coe_linearMapAt_of_mem (R := ℂ) hxb,
        norm_trivializationAt b x hxb]
  have hb := hbound u hu (cutoffCoordinates_tsupport I b η (toSection I μ s))
  have hmem := chartCoordinates_memLp I a b hη hηa hηb (toSection I μ s)
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hmem.ne) hb
  rw [smoothL2_norm_eq_eLpNorm_norm I μ, heq, eLpNorm_norm _ hu.continuous.aestronglyMeasurable]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, smoothChartL2,
    LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, chartCoordinatesLinear, u, μ] using ht

variable [CompleteSpace F]

/-- The reverse bound holds on the same original completion, without
choosing a global measurable section. -/
theorem exists_multiplierL2_norm_le_chart
    (g : SmoothRiemannianMetric I M) (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g),
      ‖multiplierL2 I (riemannianVolumeMeasure I M g) hη u‖ ≤
        C * ‖chartL2 I g a b hη hηa hηb u‖ := by
  obtain ⟨C,hC,hbound⟩ := exists_smoothMultiplier_norm_le_chart I g a b hη hηa hηb
  refine ⟨C,hC,?_⟩
  intro u
  apply isClosed_property (denseRange_smoothEmbedding I (riemannianVolumeMeasure I M g))
    (isClosed_le (multiplierL2 I (riemannianVolumeMeasure I M g) hη).continuous.norm
      (continuous_const.mul (chartL2 I g a b hη hηa hηb).continuous.norm))
  intro s
  simpa only [Pi.mul_apply, multiplierL2_smooth, chartL2_smoothEmbedding, LinearIsometry.norm_map] using hbound s

/-- A fixed cutoff detects convergence in its original localized L2 subspace.
This is the value-reconstruction criterion for supported chart approximants. -/
theorem tendsto_zero_of_chart_tendsto_zero
    (g : SmoothRiemannianMetric I M) (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    {α : Type*} {l : Filter α}
    (u : α → L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (hu : ∀ᶠ n in l, multiplierL2 I (riemannianVolumeMeasure I M g) hη (u n) = u n)
    (hchart : Tendsto (fun n => chartL2 I g a b hη hηa hηb (u n)) l (𝓝 0)) :
    Tendsto u l (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := exists_multiplierL2_norm_le_chart I g a b hη hηa hηb
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hz := hchart.norm.const_mul C
  simp only [norm_zero, mul_zero] at hz
  apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg (u n)) _ hz
  filter_upwards [hu] with n hn
  simpa only [hn] using hC (u n)

/-- Convergence of the actual chart classes determines convergence in the
original completion for sections fixed by the same cutoff. -/
theorem tendsto_of_chart_tendsto
    (g : SmoothRiemannianMetric I M) (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    {α : Type*} {l : Filter α}
    (u : α → L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (v : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (hu : ∀ᶠ n in l, multiplierL2 I (riemannianVolumeMeasure I M g) hη (u n) = u n)
    (hv : multiplierL2 I (riemannianVolumeMeasure I M g) hη v = v)
    (hchart : Tendsto (fun n => chartL2 I g a b hη hηa hηb (u n)) l
      (𝓝 (chartL2 I g a b hη hηa hηb v))) :
    Tendsto u l (𝓝 v) := by
  have hz : Tendsto (fun n => u n - v) l (𝓝 0) := by
    apply tendsto_zero_of_chart_tendsto_zero I g a b hη hηa hηb (fun n => u n - v)
    · filter_upwards [hu] with n hn
      rw [map_sub, hn, hv]
    · simpa only [map_sub, sub_self] using hchart.sub_const (chartL2 I g a b hη hηa hηb v)
  simpa only [sub_add_cancel, zero_add] using hz.add_const v

end IndexTheory.Index.LocalizedReconstruction
