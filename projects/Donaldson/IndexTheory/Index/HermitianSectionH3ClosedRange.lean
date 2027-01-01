import IndexTheory.Index.ClosedLpRange
import IndexTheory.Index.HermitianSectionH3
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.HermitianSectionH3ClosedRange
private theorem closed_submodule_iInf {X : Type*} {T : Sort*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (P : T → Submodule ℝ X) (hP : ∀ i, IsClosed (P i : Set X)) :
    IsClosed ((⨅ i, P i : Submodule ℝ X) : Set X) := by
  rw [Submodule.coe_iInf]
  exact isClosed_iInter hP

open Bundle Filter Function MeasureTheory Set
open HermitianSectionL2 HermitianSectionChartL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, NormedSpace ℝ (V x)]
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

variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)


variable [CompleteSpace F]
/-- Literal original H3 restricted by ALL admissible cutoff chart predicates.
This definition makes no identification with an intrinsic geometric range. -/
def allChartRange (S : Submodule ℝ F) :
    Submodule ℝ (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :=
  ⨅ (c : M) (d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport χ ⊆ (chartAt H c).source)
    (hd : tsupport χ ⊆ (trivializationAt F V d).baseSet),
    (ClosedLpRange.aeRangeSubmodule (μ := (volume : Measure EuStd)) S).comap
      ((((chartL2 (F := F) (V := V) I g c d χ.contMDiff hc hd).comp
        (HermitianSectionH3.inclusion (F := F) (V := V) I g ρ a b ha hb)).restrictScalars ℝ).toLinearMap)

/-- Exact membership, retaining every original chart and cutoff premise. -/
theorem mem_allChartRange (S : Submodule ℝ F)
    (u : HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb) :
    u ∈ allChartRange I g ρ a b ha hb S ↔
      ∀ (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
        (hc : tsupport χ ⊆ (chartAt H c).source)
        (hd : tsupport χ ⊆ (trivializationAt F V d).baseSet),
        ∀ᵐ x ∂(volume : Measure EuStd),
          chartL2 (F := F) (V := V) I g c d χ.contMDiff hc hd
            (HermitianSectionH3.inclusion (F := F) (V := V) I g ρ a b ha hb u) x ∈ S := by
  simp only [allChartRange,Submodule.mem_iInf,Submodule.mem_comap,
    ContinuousLinearMap.coe_coe,ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.comp_apply,ClosedLpRange.mem_aeRangeSubmodule]

/-- Closedness is inherited from ordinary-L2 range closedness and the ACTUAL
original H3-to-L2 and cutoff-chart maps. No change of norm or completion. -/
theorem isClosed_allChartRange (S : Submodule ℝ F) (hS : IsClosed (S : Set F)) :
    IsClosed (allChartRange (F := F) (V := V) I g ρ a b ha hb S :
      Set (HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb)) := by
  unfold allChartRange
  apply closed_submodule_iInf
  intro c
  apply closed_submodule_iInf
  intro d
  apply closed_submodule_iInf
  intro χ
  apply closed_submodule_iInf
  intro hc
  apply closed_submodule_iInf
  intro hd
  exact (ClosedLpRange.isClosed_aeRangeSubmodule S hS).preimage
    (((chartL2 (F := F) (V := V) I g c d χ.contMDiff hc hd).comp
      (HermitianSectionH3.inclusion (F := F) (V := V) I g ρ a b ha hb)).restrictScalars ℝ).continuous

/-- Every specified defining-chart predicate is retained. No converse from the
finite defining partition to all chart predicates is asserted. -/
theorem defining_chart_mem_of_mem (S : Submodule ℝ F)
    (u : HermitianSectionH3.H3 (F := F) (V := V) I g ρ a b ha hb)
    (hu : u ∈ allChartRange I g ρ a b ha hb S) (j : J) :
    ∀ᵐ x ∂(volume : Measure EuStd),
      chartL2 (F := F) (V := V) I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (HermitianSectionH3.inclusion (F := F) (V := V) I g ρ a b ha hb u) x ∈ S :=
  (mem_allChartRange I g ρ a b ha hb S u).mp hu (a j) (b j) (ρ j) (ha j) (hb j)

end IndexTheory.Index.HermitianSectionH3ClosedRange
