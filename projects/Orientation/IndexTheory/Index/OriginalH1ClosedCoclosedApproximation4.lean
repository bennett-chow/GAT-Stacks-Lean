import IndexTheory.Index.ActualCoulombH1WeakClosure4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalH1ClosedCoclosedApproximation4
private theorem sequence_of_dense {S X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (f : S → X) (hf : DenseRange f) (x : X) :
    ∃ s : ℕ → S, Filter.Tendsto (fun n => f (s n)) Filter.atTop (nhds x) := by
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp (hf x)
  choose s hs using hw
  refine ⟨s,?_⟩
  simpa only [hs] using ht

private theorem graph_sequence {S X Y Z W : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] [Zero Z] [Zero W]
    (e : S → X) (hdense : DenseRange e)
    (J : X → Y) (hJ : Continuous J) (D : X → Z) (hD : Continuous D)
    (B : X → W) (hB : Continuous B)
    (j : S → Y) (d : S → Z) (b : S → W)
    (hj : ∀ s, J (e s) = j s) (hd : ∀ s, D (e s) = d s)
    (hb : ∀ s, B (e s) = b s) (x : X) (hDx : D x = 0) (hBx : B x = 0) :
    ∃ s : ℕ → S, Filter.Tendsto (fun n => e (s n)) Filter.atTop (nhds x) ∧
      Filter.Tendsto (fun n => j (s n)) Filter.atTop (nhds (J x)) ∧
      Filter.Tendsto (fun n => d (s n)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n => b (s n)) Filter.atTop (nhds 0) := by
  obtain ⟨s,hs⟩ := sequence_of_dense e hdense x
  refine ⟨s,hs,?_,?_,?_⟩
  · simpa only [Function.comp_def,hj] using (hJ.tendsto x).comp hs
  · simpa only [Function.comp_def,hd,hDx] using (hD.tendsto x).comp hs
  · simpa only [Function.comp_def,hb,hBx] using (hB.tendsto x).comp hs

open ActualCoulombH1WeakClosure4
open FullExteriorH1StokesClosure4 ActualCoulombH1Kernel4 ActualExteriorSquarePrimitive4
open FullExteriorOnOriginalH1 PhysicalHodgeStarL2 DPlusOnOriginalH1 MetricTwoFormRange4
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open Manifold Spin4.WeakLocalization4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  SmoothRealCodifferential4 SmoothDPlus4 SmoothCoulombSymbol4 CoulombPrincipalSymbol4
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)


open CovectorFirstDerivativeFrame4 MetricCovectorFiniteFrame4 ActualCoulombFrameFormula4
  CoulombCutoffCommutator4 HermitianSectionChartL2 HermitianSectionLocalL2
open Spin4.DiracChartEstimate4
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))


open MeasureTheory FullExteriorChartUpper4 CoulombCutoffSupport4
open DifferentialGeometry.Integral.Measure HermitianSectionL2
open scoped ENNReal
variable [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumePositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g


open MetricCotangentH1Real MetricCotangentL2Real MetricCotangentCodifferentialH1
  FullExteriorH1Upper4 FullExteriorFrame4
variable {J : Type*} [Fintype J]
  (σ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (σ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : IsBoundedSMul ℝ (realH1Subspace Q σ a b ha hb) :=
  IsBoundedSMul.of_norm_smul_le (fun c u => by
    change ‖(c : ℂ) • u.1‖ ≤ ‖c‖ * ‖u.1‖
    simpa only [Complex.norm_real] using norm_smul_le (c : ℂ) u.1)
private local instance outputRealNS : NormedSpace ℝ
    (L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)) :=
  NormedSpace.restrictScalars ℝ ℂ _

/-- One actual smooth sequence from proved original smooth density approximates a genuine Coulomb
kernel element in original H1 and original L2, while both actual differentiated
images tend to zero. No regularity upgrade or Hodge premise is assumed. -/
theorem exists_actual_closed_coclosed_graph_sequence
    (u : realH1Subspace Q σ a b ha hb)
    (hu : coulomb1 C g q hm hq Q σ a b ha hb u = 0) :
    ∃ α : ℕ → SmoothRealOneForm (I := I) (M := M),
      Tendsto (fun n => realSmoothH1 Q σ a b ha hb (α n)) atTop (𝓝 u) ∧
      Tendsto (fun n => realSmoothEmbedding Q (α n)) atTop
        (𝓝 (MetricCotangentH1Real.realInclusion Q σ a b ha hb u)) ∧
      Tendsto (fun n => smoothEmbedding I (riemannianVolumeMeasure I M g)
        (fullExterior C g q hm hq (α n))) atTop (𝓝 0) ∧
      Tendsto (fun n => SmoothRealCodifferential4.smoothDeltaL2 Q (α n)) atTop (𝓝 0) := by
  exact graph_sequence (realSmoothH1 Q σ a b ha hb)
    (denseRange_realSmoothH1 Q σ a b ha hb)
    (MetricCotangentH1Real.realInclusion Q σ a b ha hb)
    (MetricCotangentH1Real.realInclusion Q σ a b ha hb).continuous
    (fullExterior1 C g q hm hq Q σ a b ha hb)
    (fullExterior1 C g q hm hq Q σ a b ha hb).continuous
    (delta1 Q σ a b ha hb) (delta1 Q σ a b ha hb).continuous
    (realSmoothEmbedding Q)
    (fun α => smoothEmbedding I (riemannianVolumeMeasure I M g) (fullExterior C g q hm hq α))
    (SmoothRealCodifferential4.smoothDeltaL2 Q)
    (realInclusion_smooth Q σ a b ha hb)
    (fullExterior1_smooth C g q hm hq Q σ a b ha hb)
    (delta1_smooth Q σ a b ha hb) u
    (actual_completed_closed_coclosed C g q hm hq Q σ a b ha hb u hu).2
    (actual_completed_closed_coclosed C g q hm hq Q σ a b ha hb u hu).1
end IndexTheory.Index.OriginalH1ClosedCoclosedApproximation4
#print axioms IndexTheory.Index.OriginalH1ClosedCoclosedApproximation4.exists_actual_closed_coclosed_graph_sequence
#lint- only unusedArguments simpNF synTaut
