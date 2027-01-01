import IndexTheory.Index.ActualOriginalH1WeakCharts4
import IndexTheory.Index.MetricCotangentH1Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCovectorH1WeakCharts4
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

/-- Actual original real H1 coefficients have genuine weak defining-chart
jets on the original real L2 representative, viewed in its original complex
metric cotangent bundle. No replacement weak Sobolev carrier is introduced. -/
theorem real_H1_definingChart_hasWeakPartialDeriv
    (u : realH1Subspace Q σ a b ha hb) (j : J)
    (i : Fin (Module.finrank ℝ R4)) :
    ∀ L : C4 →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun y => L (u.1.val.snd (j,some i) y))
      (fun y => L (chartL2 I g (a j) (b j) (σ j).contMDiff (ha j) (hb j)
        (realInclusion Q σ a b ha hb u).1 y)) Set.univ := by
  rw [realInclusion_original]
  exact definingChartDerivative_hasWeakPartialDeriv I g σ a b ha hb u.1 j i
end IndexTheory.Index.ActualCovectorH1WeakCharts4
#print axioms IndexTheory.Index.ActualCovectorH1WeakCharts4.real_H1_definingChart_hasWeakPartialDeriv
#lint- only unusedArguments simpNF synTaut
