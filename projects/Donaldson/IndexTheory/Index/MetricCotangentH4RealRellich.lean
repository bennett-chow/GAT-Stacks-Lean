import IndexTheory.Index.MetricCotangentH4Real
import IndexTheory.Index.HermitianSectionH4Rellich
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.MetricCotangentH4RealRellich
open MetricComplexCotangent MetricCotangentL2Real MetricCotangentH1Real MetricCotangentH3Real
open HermitianSectionChartL2 HermitianSectionH4 MetricCotangentH4Real
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)


set_option backward.isDefEq.respectTransparency true


private local instance lowerH3NormedAddCommGroup : NormedAddCommGroup
    (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb) := inferInstance

private local instance lowerH3ComplexInnerProductSpace : InnerProductSpace ℂ
    (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb) :=
  HermitianSectionH3.h3InnerProductSpace (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb

private local instance lowerH3ComplexNormedSpace : NormedSpace ℂ
    (MetricCotangentH3Real.ComplexH3 Q ρ a b ha hb) := inferInstance

private local instance complexH4NormedAddCommGroup : NormedAddCommGroup
    (ComplexH4 Q ρ a b ha hb) :=
  Submodule.normedAddCommGroup (h4Submodule (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
private local instance complexH4SeminormedAddCommGroup : SeminormedAddCommGroup
    (ComplexH4 Q ρ a b ha hb) :=
  (complexH4NormedAddCommGroup Q ρ a b ha hb).toSeminormedAddCommGroup
private local instance complexH4MetricSpace : MetricSpace
    (ComplexH4 Q ρ a b ha hb) :=
  (complexH4NormedAddCommGroup Q ρ a b ha hb).toMetricSpace


private local instance complexH4ComplexInnerProductSpace : InnerProductSpace ℂ
    (ComplexH4 Q ρ a b ha hb) :=
  HermitianSectionH4.h4InnerProductSpace (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb

private local instance complexH4ComplexNormedSpace : NormedSpace ℂ
    (ComplexH4 Q ρ a b ha hb) :=
  (complexH4ComplexInnerProductSpace Q ρ a b ha hb).toNormedSpace


set_option synthInstance.maxHeartbeats 1000000 in
private local instance complexH4T2Space : T2Space (ComplexH4 Q ρ a b ha hb) :=
  T2Space.of_injective_continuous
    (HermitianSectionH4.toH3_injective (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).continuous


set_option synthInstance.maxHeartbeats 1000000 in
private local instance complexH4RealModule : Module ℝ (ComplexH4 Q ρ a b ha hb) :=
  Submodule.module' (h4Submodule (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)


private local instance complexH4RealNormedSpace : NormedSpace ℝ (ComplexH4 Q ρ a b ha hb) :=
  NormedSpace.restrictScalars ℝ ℂ (ComplexH4 Q ρ a b ha hb)


private local instance complexH4ScalarTower : IsScalarTower ℝ ℂ (ComplexH4 Q ρ a b ha hb) where
  smul_assoc c d u := Subtype.ext (smul_assoc c d u.1)

private local instance dimensionPositive : NeZero (Module.finrank ℝ R4) :=
  ⟨by simp [MetricComplexCotangent.R4]⟩

private local instance realHigherNormedSpace : NormedSpace ℝ
    (realH4Subspace Q ρ a b ha hb) :=
  (MetricCotangentH4Real.realH4InnerProductSpace Q ρ a b ha hb).toNormedSpace

private local instance realLowerNormedSpace : NormedSpace ℝ
    (realH3Subspace Q ρ a b ha hb) :=
  (MetricCotangentH3Real.realH3InnerProductSpace Q ρ a b ha hb).toNormedSpace

set_option backward.isDefEq.respectTransparency false

/-- The exact original real H4-to-real H3 projection is compact. -/
theorem isCompactOperator_realToH3 :
    IsCompactOperator (realToH3 Q ρ a b ha hb) := by
  have hc := HermitianSectionH4Rellich.isCompactOperator_toH3
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb
  have hd := hc.comp_clm (realH4Subspace Q ρ a b ha hb).subtypeL
  exact hd.codRestrict (fun u => (realToH3 Q ρ a b ha hb u).property)
    (MetricCotangentH3Real.isClosed_realH3Subspace Q ρ a b ha hb)

private theorem compact_subsequence {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (hc : IsCompactOperator T)
    (u : ℕ → X) (B : ℝ) (hu : ∀ n, ‖u n‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : Y), StrictMono φ ∧
      Tendsto (fun n => T (u (φ n))) atTop (𝓝 v) := by
  have hcompact := hc.image_closedBall_subset_compact (f := T.toLinearMap) B
  obtain ⟨K,hK,hTK⟩ := hcompact
  have hmem (n : ℕ) : T (u n) ∈ K :=
    hTK ⟨u n,by simpa only [Metric.mem_closedBall,dist_zero_right] using hu n,rfl⟩
  obtain ⟨v,_,φ,hφ,hv⟩ := hK.tendsto_subseq hmem
  exact ⟨φ,v,hφ,hv⟩

/-- ONE subsequence of the supplied bounded real coefficient sequence converges
in the SAME real H3 and the original real L2; no new limit carrier is introduced. -/
theorem bounded_realH4_subsequence (u : ℕ → realH4Subspace Q ρ a b ha hb)
    (B : ℝ) (hu : ∀ n, ‖u n‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : realH3Subspace Q ρ a b ha hb), StrictMono φ ∧
      Tendsto (fun n => realToH3 Q ρ a b ha hb (u (φ n))) atTop (𝓝 v) ∧
      Tendsto (fun n => MetricCotangentH4Real.realInclusion Q ρ a b ha hb (u (φ n)))
        atTop (𝓝 (MetricCotangentH3Real.realInclusion Q ρ a b ha hb v)) := by
  have hseq := compact_subsequence (realToH3 Q ρ a b ha hb)
    (isCompactOperator_realToH3 Q ρ a b ha hb) u B hu
  obtain ⟨φ,v,hφ,hv⟩ := hseq
  have hL2 := ((MetricCotangentH3Real.realInclusion Q ρ a b ha hb).continuous.tendsto v).comp hv
  exact ⟨φ,v,hφ,hv,Filter.Tendsto.congr
    (fun n => (realInclusion_eq_realH3 Q ρ a b ha hb (u (φ n))).symm) hL2⟩

end IndexTheory.Index.MetricCotangentH4RealRellich
#lint- only unusedArguments simpNF synTaut
