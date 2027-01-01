import IndexTheory.Index.PhysicalConjugationL2
import IndexTheory.Index.ActualExteriorImaginaryL24
import IndexTheory.Index.HermitianSectionChartL2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualConjugationChart4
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

/-- Every containing genuine spin frame computes the same conjugation. -/
theorem conjugateSection_coordinates (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber)
    (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    ((complexCore C).localTriv i).linearMapAt ℂ x (conjugateSection C s x) =
      conjugation (((complexCore C).localTriv i).linearMapAt ℂ x (s x)) := by
  rw [((complexCore C).localTriv i).coe_linearMapAt_of_mem (R := ℂ) hx]
  exact (conjugation_action _ _).symm

/-- Whole zero-extended chart identity, with the original single output cutoff. -/
theorem conjugateSection_chart (c d : M) (χ : M → ℝ)
    (hd : tsupport χ ⊆ C.baseSet (C.indexAt d))
    (s : ContMDiffSection I C6 ∞ (complexCore C).Fiber) :
    chartCoordinatesLinear I c d χ (conjugateSection C s) =
      fun y => conjugation (chartCoordinatesLinear I c d χ s y) := by
  funext y
  by_cases hy : y ∈ chartTargetEuclid (I := I) c
  · change pushed I c (cutoffCoordinates I d χ (conjugateSection C s)) y =
      conjugation (pushed I c (cutoffCoordinates I d χ s) y)
    rw [pushed_apply_of_mem I c _ hy,pushed_apply_of_mem I c _ hy]
    change χ ((extChartAt I c).symm (toEuclidean.symm y)) • _ =
      conjugation (χ ((extChartAt I c).symm (toEuclidean.symm y)) • _)
    by_cases hx : (extChartAt I c).symm (toEuclidean.symm y) ∈ tsupport χ
    · have hp : (trivializationAt C6 (complexCore C).Fiber d).linearMapAt ℂ _
          (conjugateSection C s ((extChartAt I c).symm (toEuclidean.symm y))) =
          conjugation ((trivializationAt C6 (complexCore C).Fiber d).linearMapAt ℂ _
            (s ((extChartAt I c).symm (toEuclidean.symm y)))) :=
        conjugateSection_coordinates C s (C.indexAt d) _ (hd hx)
      rw [hp,map_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_smul,map_zero]
  · rw [show chartCoordinatesLinear I c d χ (conjugateSection C s) y = 0 from
      pushed_apply_of_notMem I c _ hy,
      show chartCoordinatesLinear I c d χ s y = 0 from pushed_apply_of_notMem I c _ hy,
      map_zero]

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

/-- Actual localized chart coordinates commute with genuine completed
conjugation, using the original scalar cutoff and original chart density. -/
theorem chartL2_conjugateL2 (a b : M) (ρ : C^∞⟮I,M;ℝ⟯)
    (hρa : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hρb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (u : L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)) :
    chartL2 (F := C6) (V := (complexCore C).Fiber) I g a b ρ.contMDiff hρa hρb
      (conjugateL2 C (riemannianVolumeMeasure I M g) u) =
    conjugation.compLpL 2 (volume : Measure EuStd)
      (chartL2 (F := C6) (V := (complexCore C).Fiber) I g a b ρ.contMDiff hρa hρb u) := by
  let J := chartL2 (F := C6) (V := (complexCore C).Fiber) I g a b ρ.contMDiff hρa hρb
  have he := (denseRange_smoothEmbedding (F := C6) (V := (complexCore C).Fiber)
      I (riemannianVolumeMeasure I M g)).equalizer
    (J.continuous.comp (conjugateL2 C (riemannianVolumeMeasure I M g)).continuous)
    ((conjugation.compLpL 2 (volume : Measure EuStd)).continuous.comp J.continuous)
    (funext fun s => by
      dsimp only [Function.comp_apply,J]
      rw [conjugateL2_smooth,chartL2_smoothEmbedding,chartL2_smoothEmbedding]
      apply Lp.ext
      have hc : smoothChartL2 I g a b ρ.contMDiff hρa hρb (conjugateSection C s) =ᵐ[volume]
          chartCoordinatesLinear I a b ρ (conjugateSection C s) :=
        (chartCoordinates_memLp I a b ρ.contMDiff hρa hρb (conjugateSection C s)).coeFn_toLp
      have hs : smoothChartL2 I g a b ρ.contMDiff hρa hρb s =ᵐ[volume]
          chartCoordinatesLinear I a b ρ s :=
        (chartCoordinates_memLp I a b ρ.contMDiff hρa hρb s).coeFn_toLp
      filter_upwards [hc,hs,conjugation.coeFn_compLpL (p := 2) (μ := (volume : Measure EuStd))
        (smoothChartL2 I g a b ρ.contMDiff hρa hρb s)] with y hcy hsy hpy
      rw [hcy,hpy,hsy]
      exact congrFun (conjugateSection_chart C a b ρ hρb s) y)
  exact congrFun he u
end IndexTheory.Index.ActualConjugationChart4
#print axioms IndexTheory.Index.ActualConjugationChart4.chartL2_conjugateL2
#lint- only unusedArguments simpNF synTaut
