import IndexTheory.Index.ActualOriginalH1NativeL24
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualOriginalNativeConvergence4
open ActualOriginalH1NativeL24
open ActualOriginalH1NativeWeak4 RealCoefficientL2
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



/-- Native values vary continuously with the ORIGINAL real H1 input. -/
theorem continuous_nativeValueL2 :
    Continuous (fun u : realH1Subspace Q σ a b ha hb =>
      nativeValueL2 Q σ a b ha hb u j η hη hχ hχc hχa V) := by
  unfold nativeValueL2
  fun_prop

/-- Both terms of the corrected native first derivative vary continuously
with the ORIGINAL H1 input; no new weak Sobolev norm is used. -/
theorem continuous_nativePartialL2 (i : Fin (Module.finrank ℝ R4)) :
    Continuous (fun u : realH1Subspace Q σ a b ha hb =>
      nativePartialL2 Q σ a b ha hb u j η hη hχ hχc hχa V i) := by
  unfold nativePartialL2
  fun_prop

/-- One unchanged original-H1 sequence supplies convergence of both native
values and corrected weak jets, with no second approximation sequence. -/
theorem tendsto_nativeValue_and_partial
    {u : ℕ → realH1Subspace Q σ a b ha hb} {v : realH1Subspace Q σ a b ha hb}
    (hu : Tendsto u atTop (𝓝 v)) (i : Fin (Module.finrank ℝ R4)) :
    Tendsto (fun n => nativeValueL2 Q σ a b ha hb (u n) j η hη hχ hχc hχa V) atTop
      (𝓝 (nativeValueL2 Q σ a b ha hb v j η hη hχ hχc hχa V)) ∧
    Tendsto (fun n => nativePartialL2 Q σ a b ha hb (u n) j η hη hχ hχc hχa V i) atTop
      (𝓝 (nativePartialL2 Q σ a b ha hb v j η hη hχ hχc hχa V i)) := by
  exact ⟨((continuous_nativeValueL2 Q σ a b ha hb j η hη hχ hχc hχa V).tendsto v).comp hu,
    ((continuous_nativePartialL2 Q σ a b ha hb j η hη hχ hχc hχa V i).tendsto v).comp hu⟩
end IndexTheory.Index.ActualOriginalNativeConvergence4
#print axioms IndexTheory.Index.ActualOriginalNativeConvergence4.tendsto_nativeValue_and_partial
#lint- only unusedArguments simpNF synTaut
