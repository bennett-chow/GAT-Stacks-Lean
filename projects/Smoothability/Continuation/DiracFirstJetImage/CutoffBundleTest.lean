import Continuation.DiracSecondCoordinate.Donor.ModelBundleTest
import Continuation.DiracSecondCoordinate.Donor.CompactChartImage
import Continuation.SpinCCompatibility.Donor.SmoothScalarSections

/-! Receiving proof. Adapted from fixed IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252,
IndexTheory/Index/SpinorFirstJetImage4.lean:158–213. The original chart-test reconstruction
is proved equal to ordinary smooth scalar multiplication, without introducing the completed
scalar-multiplier infrastructure. All functions and bundle-test values are the original ones. -/

noncomputable section
namespace IndexTheory.Index.CutoffChartLift
open Bundle Filter Set
open HermitianSectionChartL2 Spin4.WeakChartTranspose4
open DifferentialGeometry DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

omit [∀ (x : M), IsScalarTower ℝ ℂ (V x)] in
/-- The literal chart test of cutoff coordinates reconstructs the actual smooth
section `χ • s`. All chart support certificates are constructed. -/
theorem exists_cutoff_bundleTest (a b : M) (χ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (χ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (χ : M → ℝ) ⊆ (trivializationAt F V b).baseSet)
    (s : ContMDiffSection I F ∞ V) :
    let ψ : E → F := chartCoordinatesLinear I a b χ s ∘ toEuclidean
    ∃ hs : ContDiff ℝ ∞ ψ, ∃ hc : HasCompactSupport ψ,
      ∃ ht : tsupport ψ ⊆ (extChartAt I a).target,
      ∃ hbs : (extChartAt I a).symm '' tsupport ψ ⊆ (trivializationAt F V b).baseSet,
        (extChartAt I a).symm '' tsupport ψ ⊆ tsupport (χ : M → ℝ) ∧
        bundleTest a b ψ hs hc ht hbs = χ • s := by
  let ψ : E → F := chartCoordinatesLinear I a b χ s ∘ toEuclidean
  have hs : ContDiff ℝ ∞ ψ :=
    (chartCoordinates_contDiff I a b χ.contMDiff ha hb s).comp toEuclidean.contDiff
  have hsupport : tsupport ψ ⊆ (extChartAt I a) '' tsupport (χ : M → ℝ) := by
    have hpre : tsupport ψ ⊆ toEuclidean ⁻¹' tsupport
        (chartCoordinatesLinear I a b χ s) := by
      apply closure_minimal
      · intro z hz
        exact subset_tsupport _ hz
      · exact (isClosed_tsupport _).preimage toEuclidean.continuous
    intro z hz
    obtain ⟨x, hx, hxz⟩ := pushed_tsupport_subset I a
      (isClosed_tsupport (χ : M → ℝ)).isCompact ha
      (cutoffCoordinates_tsupport I b χ s) (hpre hz)
    exact ⟨x, hx, toEuclidean.injective hxz⟩
  have himg := image_extChartAt_compact_subset_target_of_subset (I := I)
    (isClosed_tsupport (χ : M → ℝ)).isCompact ha
  have hc : HasCompactSupport ψ := himg.1.of_isClosed_subset (isClosed_tsupport _) hsupport
  have ht := hsupport.trans himg.2
  have hi : (extChartAt I a).symm '' tsupport ψ ⊆ tsupport (χ : M → ℝ) := by
    rintro x ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hsupport hz
    simpa only [(extChartAt I a).left_inv
      (by simpa only [extChartAt_source] using ha hy)] using hy
  refine ⟨hs, hc, ht, hi.trans hb, hi, ?_⟩
  apply ContMDiffSection.ext
  intro x
  change (trivializationAt F V b).symmL ℝ x (modelTestPullback (I := I) a ψ x) = χ x • s x
  by_cases hx : x ∈ (extChartAt I a).source
  · rw [modelTestPullback_apply a ψ hx]
    change (trivializationAt F V b).symmL ℝ x
      (pushed I a (cutoffCoordinates I b χ s) (toEuclidean (extChartAt I a x))) = _
    rw [pushed_apply_of_mem I a _ ⟨_, (extChartAt I a).map_source hx, rfl⟩,
      ContinuousLinearEquiv.symm_apply_apply, (extChartAt I a).left_inv hx]
    change (trivializationAt F V b).symmL ℝ x
      (χ x • (trivializationAt F V b).linearMapAt ℂ x (s x)) = _
    rw [map_smul]
    by_cases hχx : x ∈ tsupport (χ : M → ℝ)
    · congr 1
      have hxb := hb hχx
      rw [(trivializationAt F V b).coe_linearMapAt_of_mem (R := ℂ) hxb]
      change (trivializationAt F V b).symmL ℝ x
        (trivializationAt F V b ⟨x, s x⟩).2 = _
      rw [← (trivializationAt F V b).continuousLinearMapAt_apply_of_mem (R := ℝ) hxb]
      exact (trivializationAt F V b).symmL_continuousLinearMapAt (R := ℝ) hxb _
    · rw [image_eq_zero_of_notMem_tsupport hχx, zero_smul, zero_smul]
  · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (by simpa only [extChartAt_source] using ha h))
    simp only [modelTestPullback, ite_eq_right hx, map_zero, hz, zero_smul]

end IndexTheory.Index.CutoffChartLift
