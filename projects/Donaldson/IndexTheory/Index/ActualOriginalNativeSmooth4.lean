import IndexTheory.Index.ActualOriginalH1NativeL24
import IndexTheory.Index.RealCoefficientL2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualOriginalNativeSmooth4
private theorem coefficient_product_fderiv {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E → F →L[ℝ] G) (f : E → F) (hA : Differentiable ℝ A) (hf : Differentiable ℝ f)
    (y v : E) :
    fderiv ℝ (fun z => A z (f z)) y v = (fderiv ℝ A y v) (f y) + A y (fderiv ℝ f y v) := by
  have h := congrArg (fun T : E →L[ℝ] G => T v)
    ((hA y).hasFDerivAt.clm_apply (hf y).hasFDerivAt).fderiv
  change fderiv ℝ (fun z => A z (f z)) y v = A y (fderiv ℝ f y v) + (fderiv ℝ A y v) (f y) at h
  exact h.trans (add_comm _ _)

open ActualOriginalH1NativeL24 ActualOriginalH1NativeWeak4 RealCoefficientL2
open ActualExteriorChart4 Spin4.WeakLocalization4 Spin4.VariationWeitzenbock4 HermitianSectionL2
open ActualNativeCovectorCoefficient4 ActualCovectorH1WeakCharts4
open MetricCovectorFiniteFrame4 WeakCoefficientProduct
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open ActualOriginalH1WeakCharts4 MetricComplexCotangent MetricCotangentH1Real
open HermitianSectionH1 HermitianSectionChartL2
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {κ : Type*} (Q : MetricCoframeCover g κ)
  {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (σ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

variable (j : J)
  (η : C^∞⟮I,M;ℝ⟯)
  (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt (b j)))
  {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
  (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) (a j))
  (V : R4)

/-- Actual smooth native component after BOTH original and native cutoffs. -/
theorem nativeValueL2_smooth_ae
    (hηone : ∀ x ∈ tsupport (σ j), η x=1)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    nativeValueL2 Q σ a b ha hb (realSmoothH1 Q σ a b ha hb α) j η hη hχ hχc hχa V =ᵐ[volume]
      (fun y => χ y * coordinateForm (a j)
        (DifferentialForm.ofCotangent (fun x => ((σ j) • α) x) ((σ j) • α).contMDiff)
          (toEuclidean.symm y) ![V]) := by
  have he := nativeValueL2_ae Q σ a b ha hb (realSmoothH1 Q σ a b ha hb α) j η hη hχ hχc hχa V
  have hs := (chartCoordinates_memLp I (a j) (b j) (σ j).contMDiff (ha j) (hb j)
    (Q.fromRealForm α)).coeFn_toLp
  filter_upwards [he,hs] with y hy hy'
  rw [hy]
  unfold nativeValue
  rw [show (realInclusion Q σ a b ha hb (realSmoothH1 Q σ a b ha hb α)).1 =
      smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm α) from rfl,
    chartL2_smoothEmbedding I g (a j) (b j) (σ j).contMDiff (ha j) (hb j)]
  change nativeCoefficient (a j) (cutoffFrameForm Q (b j) η hη) χ V y
    ((chartCoordinates_memLp I (a j) (b j) (σ j).contMDiff (ha j) (hb j)
      (Q.fromRealForm α)).toLp _ y) = _
  rw [hy']
  exact congrFun (nativeCoefficient_actual_cutoff Q (a j) (b j) (σ j) η
    (hb j) hη hηone hχa α V) y

/-- The actual native weak partial of a smooth input equals its genuine
classical partial. The whole-function cutoff/coframe identity is rewritten
BEFORE differentiating; both coefficient and original-jet terms are retained. -/
theorem nativePartialL2_smooth_ae
    (hηone : ∀ x ∈ tsupport (σ j), η x=1)
    (α : SmoothRealOneForm (I := I) (M := M)) (i : Fin (Module.finrank ℝ R4)) :
    nativePartialL2 Q σ a b ha hb (realSmoothH1 Q σ a b ha hb α) j η hη hχ hχc hχa V i =ᵐ[volume]
      (fun y => fderiv ℝ (fun z => χ z * coordinateForm (a j)
        (DifferentialForm.ofCotangent (fun x => ((σ j) • α) x) ((σ j) • α).contMDiff)
          (toEuclidean.symm z) ![V]) y (EuclideanSpace.single i 1)) := by
  let A := nativeCoefficient (a j) (cutoffFrameForm Q (b j) η hη) χ V
  let F := chartCoordinatesLinear I (a j) (b j) (σ j) (Q.fromRealForm α)
  have hA := (nativeCoefficient_contDiff (a j) (cutoffFrameForm Q (b j) η hη) hχ hχa V).differentiable (by simp)
  have hF := (chartCoordinates_contDiff I (a j) (b j) (σ j).contMDiff (ha j) (hb j)
    (Q.fromRealForm α)).differentiable (by simp)
  have hwhole := nativeCoefficient_actual_cutoff Q (a j) (b j) (σ j) η (hb j) hη hηone hχa α V
  have he := nativePartialL2_ae Q σ a b ha hb (realSmoothH1 Q σ a b ha hb α) j η hη hχ hχc hχa V i
  let U := chartL2 I g (a j) (b j) (σ j).contMDiff (ha j) (hb j)
    (realInclusion Q σ a b ha hb (realSmoothH1 Q σ a b ha hb α)).1
  have h₀ : U =ᵐ[volume] F := by
    change chartL2 I g (a j) (b j) (σ j).contMDiff (ha j) (hb j)
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm α)) =ᵐ[volume] F
    rw [chartL2_smoothEmbedding I g (a j) (b j) (σ j).contMDiff (ha j) (hb j)]
    exact (chartCoordinates_memLp I (a j) (b j) (σ j).contMDiff (ha j) (hb j)
      (Q.fromRealForm α)).coeFn_toLp
  have h₁ : (fun y => (realSmoothH1 Q σ a b ha hb α).1.val.snd (j,some i) y) =ᵐ[volume]
      (fun y => fderiv ℝ F y (EuclideanSpace.single i 1)) :=
    (chartCoordinates_fderiv_memLp I (a j) (b j) (σ j).contMDiff (ha j) (hb j)
      (Q.fromRealForm α) (EuclideanSpace.single i 1)).coeFn_toLp
  filter_upwards [he,h₀,h₁] with y hy hy₀ hy₁
  rw [hy]
  unfold nativePartial
  change (fderiv ℝ A y (EuclideanSpace.single i 1)) (U y) +
    A y ((realSmoothH1 Q σ a b ha hb α).1.val.snd (j,some i) y) = _
  rw [hy₀,hy₁,←hwhole]
  exact (coefficient_product_fderiv A F hA hF y (EuclideanSpace.single i 1)).symm
end IndexTheory.Index.ActualOriginalNativeSmooth4
#print axioms IndexTheory.Index.ActualOriginalNativeSmooth4.nativePartialL2_smooth_ae
#lint- only unusedArguments simpNF synTaut
