import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import IndexTheory.Index.PhysicalConjugationL2
import IndexTheory.Index.ActualExteriorImaginaryL24
import IndexTheory.Index.HermitianSectionChartL2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualPhysicalChartSupport4
open PhysicalConjugationL2 ActualExteriorImaginaryL24
open Bundle Set Filter MeasureTheory DifferentialGeometry
open MetricComplexTwoForm4 MetricTwoFormRange4
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : Spin4.SpinCCocycle4 I M ι)

variable [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  (g : SmoothRiemannianMetric I M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open DifferentialGeometry.Integral.Measure
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumePositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
private local instance outputRealNS : NormedSpace ℝ
    (L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)) :=
  NormedSpace.restrictScalars ℝ ℂ _
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

/-- The genuine completed physical chart remains zero almost everywhere
outside its actual chart target. This is proved from smooth zero extension and
original physical smooth density, with no support premise on a rough representative. -/
theorem chartL2_zero_outside_target (a b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hρa : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hρb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (u : L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)) :
    ∀ᵐ y ∂(volume : Measure EuStd), y ∉ chartTargetEuclid (I := I) a →
      chartL2 (F := C6) (V := (complexCore C).Fiber) I g a b ρ.contMDiff hρa hρb u y=0 := by
  let J := chartL2 (F := C6) (V := (complexCore C).Fiber) I g a b ρ.contMDiff hρa hρb
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp
    ((denseRange_smoothEmbedding (F := C6) (V := (complexCore C).Fiber)
      I (riemannianVolumeMeasure I M g)) u)
  choose s hs using hw
  have ht' : Tendsto (fun n => J (smoothEmbedding I (riemannianVolumeMeasure I M g) (s n)))
      atTop (𝓝 (J u)) := by
    simpa only [Function.comp_def,hs] using (J.continuous.tendsto u).comp ht
  obtain ⟨ns,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp ht').exists_seq_tendsto_ae
  have hz : ∀ n : ℕ, ∀ᵐ y ∂(volume : Measure EuStd), y ∉ chartTargetEuclid (I := I) a →
      J (smoothEmbedding I (riemannianVolumeMeasure I M g) (s n)) y=0 := by
    intro n
    have hj : J (smoothEmbedding I (riemannianVolumeMeasure I M g) (s n)) =
        smoothChartL2 I g a b ρ.contMDiff hρa hρb (s n) :=
      chartL2_smoothEmbedding I g a b ρ.contMDiff hρa hρb (s n)
    rw [hj]
    filter_upwards [(chartCoordinates_memLp I a b ρ.contMDiff hρa hρb (s n)).coeFn_toLp]
      with y hy
    intro hya
    exact hy.trans (pushed_apply_of_notMem I a _ hya)
  filter_upwards [hn,ae_all_iff.mpr hz] with y hny hzy
  intro hya
  have he : (fun n => J (smoothEmbedding I (riemannianVolumeMeasure I M g) (s (ns n))) y) =
      (fun _ : ℕ => (0 : C6)) := funext fun n => hzy (ns n) hya
  rw [he] at hny
  exact tendsto_nhds_unique hny tendsto_const_nhds
end IndexTheory.Index.ActualPhysicalChartSupport4
#print axioms IndexTheory.Index.ActualPhysicalChartSupport4.chartL2_zero_outside_target
#lint- only unusedArguments simpNF synTaut
