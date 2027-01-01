import IndexTheory.Index.HermitianSectionLocalizedReconstruction
import IndexTheory.Index.SpinorWeakChartTranspose4

/-!
# Original L2 recovery from one actual cutoff chart

A reverse estimate compares the original localized section with its actual
Euclidean chart class. It is extended by density on the original completion.
No inverse onto all measurable bundle sections is postulated.
-/
noncomputable section
namespace IndexTheory.Index.ChartTestReconstruction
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
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, NormedSpace ℝ (V x)]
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

open Spin4.WeakChartTranspose4
open DifferentialGeometry.Analysis.Sobolev.Chart

/-- The existing bundle test viewed on the original smooth L2 carrier. -/
def liftTest (g : SmoothRiemannianMetric I M) (a b : M) (ψ : E → F)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet) :
    SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) :=
  bundleTest a b ψ hψ hψc hψt hψb

omit [I.Boundaryless] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
theorem liftTest_coordinates (g : SmoothRiemannianMetric I M) (a b : M) (ψ : E → F)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet) (x : M) :
    coordinates I (riemannianVolumeMeasure I M g) b
      (liftTest I g a b ψ hψ hψc hψt hψb) x = modelTestPullback (I := I) a ψ x := by
  by_cases hx : x ∈ (trivializationAt F V b).baseSet
  · rw [coordinates, (trivializationAt F V b).coe_linearMapAt_of_mem (R := ℂ) hx]
    exact bundleTest_coordinates a b ψ hψ hψc hψt hψb hx
  · have hz : modelTestPullback (I := I) a ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun hs => hx (hψb (modelTestPullback_tsupport a hψc hψt hs)))
    change (trivializationAt F V b).linearMapAt ℂ x
      ((trivializationAt F V b).symmL ℝ x (modelTestPullback (I := I) a ψ x)) = _
    rw [hz, map_zero, map_zero]

omit [I.Boundaryless] [SecondCountableTopology F]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [UnitaryAtlas F V] in
/-- The actual chart map recovers the input at every point, with the genuine
model-to-Euclidean equivalence explicitly retained. -/
theorem chartCoordinates_liftTest (g : SmoothRiemannianMetric I M) (a b : M) (ψ : E → F)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet)
    (η : M → ℝ) (hηone : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1) :
    chartCoordinatesLinear I a b η
      (toSection I _ (liftTest I g a b ψ hψ hψc hψt hψb)) = ψ ∘ toEuclidean.symm := by
  funext y
  change pushed I a (fun x => η x • coordinates I (riemannianVolumeMeasure I M g) b
    (liftTest I g a b ψ hψ hψc hψt hψb) x) y = ψ (toEuclidean.symm y)
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · rw [pushed_apply_of_mem I a _ hy, liftTest_coordinates]
    have hz : toEuclidean.symm y ∈ (extChartAt I a).target := by
      obtain ⟨z,hz,rfl⟩ := hy
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
    rw [modelTestPullback_inverseChart a hz]
    by_cases hs : ψ (toEuclidean.symm y) = 0
    · simp only [hs, smul_zero]
    · rw [hηone _ ⟨_,subset_tsupport ψ hs,rfl⟩,one_smul]
  · rw [pushed_apply_of_notMem I a _ hy]
    symm
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    apply hy
    exact ⟨toEuclidean.symm y,hψt hz,ContinuousLinearEquiv.apply_symm_apply _ _⟩

omit [I.Boundaryless] [SecondCountableTopology F] [UnitaryAtlas F V] in
/-- A lifted chart test is fixed by any original cutoff equal to one on its
actual reconstructed support. -/
theorem smoothMultiplier_liftTest (g : SmoothRiemannianMetric I M) (a b : M) (ψ : E → F)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet)
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηone : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1) :
    smoothMultiplier I (riemannianVolumeMeasure I M g) hη
      (liftTest I g a b ψ hψ hψc hψt hψb) = liftTest I g a b ψ hψ hψc hψt hψb := by
  apply ContMDiffSection.ext
  intro x
  change η x • bundleTest (V := V) (I := I) a b ψ hψ hψc hψt hψb x =
    bundleTest (V := V) (I := I) a b ψ hψ hψc hψt hψb x
  by_cases hx : x ∈ (extChartAt I a).symm '' tsupport ψ
  · rw [hηone x hx,one_smul]
  · have hz : bundleTest (V := V) (I := I) a b ψ hψ hψc hψt hψb x = 0 := by
      apply norm_eq_zero.mp
      exact image_eq_zero_of_notMem_tsupport (f := fun z =>
        ‖bundleTest (V := V) (I := I) a b ψ hψ hψc hψt hψb z‖)
        (fun hs => hx (bundleTest_tsupport a b ψ hψ hψc hψt hψb hs))
    change η x • bundleTest (V := V) (I := I) a b ψ hψ hψc hψt hψb x = _
    simp only [hz,smul_zero]

variable [CompleteSpace F]

omit [I.Boundaryless] [SecondCountableTopology F] [CompleteSpace F] in
theorem multiplierL2_liftTest (g : SmoothRiemannianMetric I M) (a b : M) (ψ : E → F)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet)
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηone : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1) :
    multiplierL2 I (riemannianVolumeMeasure I M g) hη
      (smoothEmbedding I _ (liftTest I g a b ψ hψ hψc hψt hψb)) =
        smoothEmbedding I _ (liftTest I g a b ψ hψ hψc hψt hψb) := by
  rw [multiplierL2_smooth, smoothMultiplier_liftTest I g a b ψ hψ hψc hψt hψb hη hηone]

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- The actual completed chart class of the reconstructed smooth section has
literally the specified model-coordinate representative almost everywhere. -/
theorem chartL2_liftTest_ae (g : SmoothRiemannianMetric I M) (a b : M) (ψ : E → F)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet)
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    (hηone : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1) :
    chartL2 I g a b hη hηa hηb
      (smoothEmbedding I _ (liftTest I g a b ψ hψ hψc hψt hψb)) =ᵐ[volume]
        ψ ∘ toEuclidean.symm := by
  rw [chartL2_smoothEmbedding]
  have hm := chartCoordinates_memLp I a b hη hηa hηb
    (toSection I _ (liftTest I g a b ψ hψ hψc hψt hψb))
  change (hm.toLp _) =ᵐ[volume] _
  exact hm.coeFn_toLp.trans (Eventually.of_forall fun y =>
    congrFun (chartCoordinates_liftTest I g a b ψ hψ hψc hψt hψb η hηone) y)

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
/-- Equality in the actual Euclidean Lp carrier, independent of the supplied
proof of integrability of the model-coordinate test. -/
theorem chartL2_liftTest (g : SmoothRiemannianMetric I M) (a b : M) (ψ : E → F)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet)
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    (hηone : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1)
    (hmem : MemLp (ψ ∘ toEuclidean.symm) 2 volume) :
    chartL2 I g a b hη hηa hηb
      (smoothEmbedding I _ (liftTest I g a b ψ hψ hψc hψt hψb)) =
        hmem.toLp (ψ ∘ toEuclidean.symm) := by
  apply Lp.ext
  exact (chartL2_liftTest_ae I g a b ψ hψ hψc hψt hψb hη hηa hηb hηone).trans
    hmem.coeFn_toLp.symm

/-- Actual chart-test approximants converge as ORIGINAL bundle sections when
their actual Euclidean Lp classes converge and a common cutoff fixes the target. -/
theorem tendsto_liftTest (g : SmoothRiemannianMetric I M) (a b : M)
    {α : Type*} {l : Filter α} (ψ : α → E → F)
    (hψ : ∀ n, ContDiff ℝ ∞ (ψ n)) (hψc : ∀ n, HasCompactSupport (ψ n))
    (hψt : ∀ n, tsupport (ψ n) ⊆ (extChartAt I a).target)
    (hψb : ∀ n, (extChartAt I a).symm '' tsupport (ψ n) ⊆ (trivializationAt F V b).baseSet)
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    (hηone : ∀ n, ∀ x ∈ (extChartAt I a).symm '' tsupport (ψ n), η x = 1)
    (hmem : ∀ n, MemLp (ψ n ∘ toEuclidean.symm) 2 volume)
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) hη u = u)
    (hlim : Tendsto (fun n => (hmem n).toLp (ψ n ∘ toEuclidean.symm)) l
      (𝓝 (chartL2 I g a b hη hηa hηb u))) :
    Tendsto (fun n => smoothEmbedding I _
      (liftTest I g a b (ψ n) (hψ n) (hψc n) (hψt n) (hψb n))) l (𝓝 u) := by
  refine LocalizedReconstruction.tendsto_of_chart_tendsto I g a b hη hηa hηb _ u
    (Eventually.of_forall fun n => multiplierL2_liftTest I g a b (ψ n) (hψ n)
      (hψc n) (hψt n) (hψb n) hη (hηone n)) hu ?_
  have he : (fun n => chartL2 I g a b hη hηa hηb
      (smoothEmbedding I _ (liftTest I g a b (ψ n) (hψ n) (hψc n) (hψt n) (hψb n)))) =
      (fun n => (hmem n).toLp (ψ n ∘ toEuclidean.symm)) := by
    funext n
    exact chartL2_liftTest I g a b (ψ n) (hψ n) (hψc n) (hψt n) (hψb n) hη hηa hηb (hηone n) (hmem n)
  rw [he]
  exact hlim

end IndexTheory.Index.ChartTestReconstruction
