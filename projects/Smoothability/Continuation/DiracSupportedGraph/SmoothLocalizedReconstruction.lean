import Continuation.DiracSupportedGraph.ScalarMultiplier
import Continuation.SpinCCompatibility.Donor.HermitianSectionChartL2
import Continuation.SpinCCompatibility.Donor.SectionL2Norm
import Continuation.SpinCCompatibility.Analysis.ReverseChartNorm
import Continuation.SpinCCompatibility.Donor.SpinorL2Space4

/-! Selected exact donor smooth localized reverse estimate.
Uses the original smooth chart map and the frozen actual metric-volume comparison;
no donor completed chartL2 or local-L2 overlap layer is imported. -/
noncomputable section
namespace IndexTheory.Index.LocalizedReconstruction
open Bundle Filter Function MeasureTheory Set
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionChartL2
open HermitianSectionChartReconstruction HermitianScalarMultiplier
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
open scoped IndexTheory.Index.ComplexSmoothSections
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
  Spin4.volumeFinite g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  Spin4.volumeOpenPositive g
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
    rw [smoothMultiplier_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
      norm_smul, RCLike.norm_ofReal]
    change |η x| * ‖toSection I μ s x‖ =
      ‖η x • (trivializationAt F V b).linearMapAt ℂ x (toSection I μ s x)‖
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

end IndexTheory.Index.LocalizedReconstruction
