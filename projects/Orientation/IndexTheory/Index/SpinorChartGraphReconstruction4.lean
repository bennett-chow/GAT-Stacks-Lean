import IndexTheory.Index.HermitianSectionChartTestReconstruction
import IndexTheory.Index.SpinorChartCoefficients4

/-! Exact chart coordinates and support of the ORIGINAL smooth Dirac images
of compact chart tests. These are reconstruction identities; no weak regularity
or equality with a separately defined formal transpose is assumed. -/
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
noncomputable section
namespace IndexTheory.Index.Spin4.ChartGraphReconstruction4
open Bundle Filter Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionChartL2 HermitianScalarMultiplier
open DifferentialGeometry.Analysis.Sobolev.Chart WeakDirac4 WeakChartTranspose4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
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

set_option backward.isDefEq.respectTransparency false in
theorem positiveChartTest_output_fixed (a b : M) (ψ : E4 → positiveSpinors)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ (extChartAt I a).target)
    (hb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (he : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1) :
    multiplierL2 I (riemannianVolumeMeasure I M g) hη
      (smoothEmbedding I _ (positiveTestOperator A g q hmatch R
        (positiveChartTest g a b ψ hs hc ht hb))) =
      smoothEmbedding I _ (positiveTestOperator A g q hmatch R
        (positiveChartTest g a b ψ hs hc ht hb)) := by
  rw [multiplierL2_smooth]
  congr 1
  apply ContMDiffSection.ext
  intro x
  change η x • bundleDiracPlus A g q (bundleTest a b ψ hs hc ht hb) x =
    bundleDiracPlus A g q (bundleTest a b ψ hs hc ht hb) x
  by_cases hx : x ∈ (extChartAt I a).symm '' tsupport ψ
  · rw [he x hx,one_smul]
  · rw [bundleDiracPlus_eq_zero_of_notMem_tsupport A g q _
      (fun hz => hx (bundleTest_tsupport a b ψ hs hc ht hb hz)),smul_zero]

set_option backward.isDefEq.respectTransparency false in
theorem positiveChartTest_output_coordinates (a b : M) (ψ : E4 → positiveSpinors)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ (extChartAt I a).target)
    (hb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    (η : M → ℝ) (he : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1) :
    chartCoordinatesLinear I a b η (toSection I _
      (positiveTestOperator A g q hmatch R (positiveChartTest g a b ψ hs hc ht hb))) =
        positiveChartExpression A g q a b ψ ∘ toEuclidean.symm := by
  funext y
  change pushed I a (fun x => η x • coordinates I (riemannianVolumeMeasure I M g) b
    (positiveTestOperator A g q hmatch R (positiveChartTest g a b ψ hs hc ht hb)) x) y =
      positiveChartExpression A g q a b ψ (toEuclidean.symm y)
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · rw [pushed_apply_of_mem I a _ hy]
    have hz : toEuclidean.symm y ∈ (extChartAt I a).target := by
      obtain ⟨z,hz,rfl⟩ := hy
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
    have hd : coordinates I (riemannianVolumeMeasure I M g) b
        (positiveTestOperator A g q hmatch R (positiveChartTest g a b ψ hs hc ht hb))
        ((extChartAt I a).symm (toEuclidean.symm y)) =
          positiveChartExpression A g q a b ψ (toEuclidean.symm y) :=
      positiveChartTest_dirac_on_target A g q hmatch R a b ψ hs hc ht hb hz
    rw [hd]
    by_cases hk : toEuclidean.symm y ∈ tsupport ψ
    · rw [he _ ⟨_,hk,rfl⟩,one_smul]
    · simp only [positiveChartExpression,fderiv_of_notMem_tsupport ℝ hk,
        image_eq_zero_of_notMem_tsupport hk,zero_apply,map_zero,
        add_zero,Finset.sum_const_zero,smul_zero]
  · rw [pushed_apply_of_notMem I a _ hy]
    have hk : toEuclidean.symm y ∉ tsupport ψ := by
      intro hk
      exact hy ⟨_,ht hk,ContinuousLinearEquiv.apply_symm_apply _ _⟩
    simp only [positiveChartExpression,fderiv_of_notMem_tsupport ℝ hk,
      image_eq_zero_of_notMem_tsupport hk,zero_apply,map_zero,
      add_zero,Finset.sum_const_zero]

set_option backward.isDefEq.respectTransparency false in
theorem positiveChartTest_output_chartL2_ae (a b : M) (ψ : E4 → positiveSpinors)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ (extChartAt I a).target)
    (hb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (he : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1) :
    chartL2 I g a b hη hηa hηb (smoothEmbedding I _
      (positiveTestOperator A g q hmatch R (positiveChartTest g a b ψ hs hc ht hb))) =ᵐ[volume]
        positiveChartExpression A g q a b ψ ∘ toEuclidean.symm := by
  rw [chartL2_smoothEmbedding]
  have hm := chartCoordinates_memLp I a b hη hηa hηb (toSection I _
    (positiveTestOperator A g q hmatch R (positiveChartTest g a b ψ hs hc ht hb)))
  change (hm.toLp _) =ᵐ[volume] _
  exact hm.coeFn_toLp.trans (Eventually.of_forall fun y =>
    congrFun (positiveChartTest_output_coordinates A g q hmatch R a b ψ hs hc ht hb η he) y)

set_option backward.isDefEq.respectTransparency false in
theorem negativeChartTest_output_fixed (a b : M) (ψ : E4 → negativeSpinors)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ (extChartAt I a).target)
    (hb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (he : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1) :
    multiplierL2 I (riemannianVolumeMeasure I M g) hη
      (smoothEmbedding I _ (negativeTestOperator A g q hmatch R
        (negativeChartTest g a b ψ hs hc ht hb))) =
      smoothEmbedding I _ (negativeTestOperator A g q hmatch R
        (negativeChartTest g a b ψ hs hc ht hb)) := by
  rw [multiplierL2_smooth]
  congr 1
  apply ContMDiffSection.ext
  intro x
  change η x • bundleDiracMinus A g q (bundleTest a b ψ hs hc ht hb) x =
    bundleDiracMinus A g q (bundleTest a b ψ hs hc ht hb) x
  by_cases hx : x ∈ (extChartAt I a).symm '' tsupport ψ
  · rw [he x hx,one_smul]
  · rw [bundleDiracMinus_eq_zero_of_notMem_tsupport A g q _
      (fun hz => hx (bundleTest_tsupport a b ψ hs hc ht hb hz)),smul_zero]

set_option backward.isDefEq.respectTransparency false in
theorem negativeChartTest_output_coordinates (a b : M) (ψ : E4 → negativeSpinors)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ (extChartAt I a).target)
    (hb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    (η : M → ℝ) (he : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1) :
    chartCoordinatesLinear I a b η (toSection I _
      (negativeTestOperator A g q hmatch R (negativeChartTest g a b ψ hs hc ht hb))) =
        negativeChartExpression A g q a b ψ ∘ toEuclidean.symm := by
  funext y
  change pushed I a (fun x => η x • coordinates I (riemannianVolumeMeasure I M g) b
    (negativeTestOperator A g q hmatch R (negativeChartTest g a b ψ hs hc ht hb)) x) y =
      negativeChartExpression A g q a b ψ (toEuclidean.symm y)
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · rw [pushed_apply_of_mem I a _ hy]
    have hz : toEuclidean.symm y ∈ (extChartAt I a).target := by
      obtain ⟨z,hz,rfl⟩ := hy
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz
    have hd : coordinates I (riemannianVolumeMeasure I M g) b
        (negativeTestOperator A g q hmatch R (negativeChartTest g a b ψ hs hc ht hb))
        ((extChartAt I a).symm (toEuclidean.symm y)) =
          negativeChartExpression A g q a b ψ (toEuclidean.symm y) :=
      negativeChartTest_dirac_on_target A g q hmatch R a b ψ hs hc ht hb hz
    rw [hd]
    by_cases hk : toEuclidean.symm y ∈ tsupport ψ
    · rw [he _ ⟨_,hk,rfl⟩,one_smul]
    · simp only [negativeChartExpression,fderiv_of_notMem_tsupport ℝ hk,
        image_eq_zero_of_notMem_tsupport hk,zero_apply,map_zero,
        add_zero,Finset.sum_const_zero,smul_zero]
  · rw [pushed_apply_of_notMem I a _ hy]
    have hk : toEuclidean.symm y ∉ tsupport ψ := by
      intro hk
      exact hy ⟨_,ht hk,ContinuousLinearEquiv.apply_symm_apply _ _⟩
    simp only [negativeChartExpression,fderiv_of_notMem_tsupport ℝ hk,
      image_eq_zero_of_notMem_tsupport hk,zero_apply,map_zero,
      add_zero,Finset.sum_const_zero]

set_option backward.isDefEq.respectTransparency false in
theorem negativeChartTest_output_chartL2_ae (a b : M) (ψ : E4 → negativeSpinors)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ (extChartAt I a).target)
    (hb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (he : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1) :
    chartL2 I g a b hη hηa hηb (smoothEmbedding I _
      (negativeTestOperator A g q hmatch R (negativeChartTest g a b ψ hs hc ht hb))) =ᵐ[volume]
        negativeChartExpression A g q a b ψ ∘ toEuclidean.symm := by
  rw [chartL2_smoothEmbedding]
  have hm := chartCoordinates_memLp I a b hη hηa hηb (toSection I _
    (negativeTestOperator A g q hmatch R (negativeChartTest g a b ψ hs hc ht hb)))
  change (hm.toLp _) =ᵐ[volume] _
  exact hm.coeFn_toLp.trans (Eventually.of_forall fun y =>
    congrFun (negativeChartTest_output_coordinates A g q hmatch R a b ψ hs hc ht hb η he) y)

include hmatch R in
set_option backward.isDefEq.respectTransparency false in
theorem positiveChartTest_output_memLp (a b : M) (ψ : E4 → positiveSpinors)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ (extChartAt I a).target)
    (hb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (he : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1) :
    MemLp (positiveChartExpression A g q a b ψ ∘ toEuclidean.symm) 2 volume := by
  have hm := chartCoordinates_memLp I a b hη hηa hηb (toSection I _
    (positiveTestOperator A g q hmatch R (positiveChartTest g a b ψ hs hc ht hb)))
  rwa [positiveChartTest_output_coordinates A g q hmatch R a b ψ hs hc ht hb η he] at hm

set_option backward.isDefEq.respectTransparency false in
theorem positiveChartTest_output_chartL2 (a b : M) (ψ : E4 → positiveSpinors)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ (extChartAt I a).target)
    (hb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (he : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1) :
    chartL2 I g a b hη hηa hηb (smoothEmbedding I _
      (positiveTestOperator A g q hmatch R (positiveChartTest g a b ψ hs hc ht hb))) =
        (positiveChartTest_output_memLp A g q hmatch R a b ψ hs hc ht hb hη hηa hηb he).toLp
          (positiveChartExpression A g q a b ψ ∘ toEuclidean.symm) := by
  apply Lp.ext
  exact (positiveChartTest_output_chartL2_ae A g q hmatch R a b ψ hs hc ht hb hη hηa hηb he).trans
    (MemLp.coeFn_toLp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Convergence of the actual coordinate Dirac images implies convergence of
the ORIGINAL smooth Dirac images to an original cutoff-supported target. -/
theorem positiveChartTest_output_tendsto (a b : M)
    {α : Type*} {l : Filter α} (ψ : α → E4 → positiveSpinors)
    (hs : ∀ n, ContDiff ℝ ∞ (ψ n)) (hc : ∀ n, HasCompactSupport (ψ n))
    (ht : ∀ n, tsupport (ψ n) ⊆ (extChartAt I a).target)
    (hb : ∀ n, (extChartAt I a).symm '' tsupport (ψ n) ⊆ C.baseSet (C.indexAt b))
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (he : ∀ n, ∀ x ∈ (extChartAt I a).symm '' tsupport (ψ n), η x = 1)
    (f : NegativeL2Space C g)
    (hf : multiplierL2 I (riemannianVolumeMeasure I M g) hη f = f)
    (hlim : Tendsto (fun n => (positiveChartTest_output_memLp A g q hmatch R a b (ψ n)
      (hs n) (hc n) (ht n) (hb n) hη hηa hηb (he n)).toLp
        (positiveChartExpression A g q a b (ψ n) ∘ toEuclidean.symm)) l
          (𝓝 (chartL2 I g a b hη hηa hηb f))) :
    Tendsto (fun n => smoothEmbedding I _ (positiveTestOperator A g q hmatch R
      (positiveChartTest g a b (ψ n) (hs n) (hc n) (ht n) (hb n)))) l (𝓝 f) := by
  refine LocalizedReconstruction.tendsto_of_chart_tendsto I g a b hη hηa hηb _ f
    (Eventually.of_forall fun n => positiveChartTest_output_fixed A g q hmatch R a b (ψ n)
      (hs n) (hc n) (ht n) (hb n) hη (he n)) hf ?_
  have heq : (fun n => chartL2 I g a b hη hηa hηb (smoothEmbedding I _
      (positiveTestOperator A g q hmatch R (positiveChartTest g a b (ψ n) (hs n) (hc n) (ht n) (hb n))))) =
      (fun n => (positiveChartTest_output_memLp A g q hmatch R a b (ψ n)
        (hs n) (hc n) (ht n) (hb n) hη hηa hηb (he n)).toLp
          (positiveChartExpression A g q a b (ψ n) ∘ toEuclidean.symm)) := by
    funext n
    exact positiveChartTest_output_chartL2 A g q hmatch R a b (ψ n) (hs n) (hc n) (ht n) (hb n)
      hη hηa hηb (he n)
  rw [heq]
  exact hlim

include hmatch R in
set_option backward.isDefEq.respectTransparency false in
theorem negativeChartTest_output_memLp (a b : M) (ψ : E4 → negativeSpinors)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ (extChartAt I a).target)
    (hb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (he : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1) :
    MemLp (negativeChartExpression A g q a b ψ ∘ toEuclidean.symm) 2 volume := by
  have hm := chartCoordinates_memLp I a b hη hηa hηb (toSection I _
    (negativeTestOperator A g q hmatch R (negativeChartTest g a b ψ hs hc ht hb)))
  rwa [negativeChartTest_output_coordinates A g q hmatch R a b ψ hs hc ht hb η he] at hm

set_option backward.isDefEq.respectTransparency false in
theorem negativeChartTest_output_chartL2 (a b : M) (ψ : E4 → negativeSpinors)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ (extChartAt I a).target)
    (hb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (he : ∀ x ∈ (extChartAt I a).symm '' tsupport ψ, η x = 1) :
    chartL2 I g a b hη hηa hηb (smoothEmbedding I _
      (negativeTestOperator A g q hmatch R (negativeChartTest g a b ψ hs hc ht hb))) =
        (negativeChartTest_output_memLp A g q hmatch R a b ψ hs hc ht hb hη hηa hηb he).toLp
          (negativeChartExpression A g q a b ψ ∘ toEuclidean.symm) := by
  apply Lp.ext
  exact (negativeChartTest_output_chartL2_ae A g q hmatch R a b ψ hs hc ht hb hη hηa hηb he).trans
    (MemLp.coeFn_toLp _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Convergence of the actual coordinate Dirac images implies convergence of
the ORIGINAL smooth Dirac images to an original cutoff-supported target. -/
theorem negativeChartTest_output_tendsto (a b : M)
    {α : Type*} {l : Filter α} (ψ : α → E4 → negativeSpinors)
    (hs : ∀ n, ContDiff ℝ ∞ (ψ n)) (hc : ∀ n, HasCompactSupport (ψ n))
    (ht : ∀ n, tsupport (ψ n) ⊆ (extChartAt I a).target)
    (hb : ∀ n, (extChartAt I a).symm '' tsupport (ψ n) ⊆ C.baseSet (C.indexAt b))
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (he : ∀ n, ∀ x ∈ (extChartAt I a).symm '' tsupport (ψ n), η x = 1)
    (f : PositiveL2Space C g)
    (hf : multiplierL2 I (riemannianVolumeMeasure I M g) hη f = f)
    (hlim : Tendsto (fun n => (negativeChartTest_output_memLp A g q hmatch R a b (ψ n)
      (hs n) (hc n) (ht n) (hb n) hη hηa hηb (he n)).toLp
        (negativeChartExpression A g q a b (ψ n) ∘ toEuclidean.symm)) l
          (𝓝 (chartL2 I g a b hη hηa hηb f))) :
    Tendsto (fun n => smoothEmbedding I _ (negativeTestOperator A g q hmatch R
      (negativeChartTest g a b (ψ n) (hs n) (hc n) (ht n) (hb n)))) l (𝓝 f) := by
  refine LocalizedReconstruction.tendsto_of_chart_tendsto I g a b hη hηa hηb _ f
    (Eventually.of_forall fun n => negativeChartTest_output_fixed A g q hmatch R a b (ψ n)
      (hs n) (hc n) (ht n) (hb n) hη (he n)) hf ?_
  have heq : (fun n => chartL2 I g a b hη hηa hηb (smoothEmbedding I _
      (negativeTestOperator A g q hmatch R (negativeChartTest g a b (ψ n) (hs n) (hc n) (ht n) (hb n))))) =
      (fun n => (negativeChartTest_output_memLp A g q hmatch R a b (ψ n)
        (hs n) (hc n) (ht n) (hb n) hη hηa hηb (he n)).toLp
          (negativeChartExpression A g q a b (ψ n) ∘ toEuclidean.symm)) := by
    funext n
    exact negativeChartTest_output_chartL2 A g q hmatch R a b (ψ n) (hs n) (hc n) (ht n) (hb n)
      hη hηa hηb (he n)
  rw [heq]
  exact hlim

end IndexTheory.Index.Spin4.ChartGraphReconstruction4
