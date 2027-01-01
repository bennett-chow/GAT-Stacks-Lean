import IndexTheory.Index.SpinorReferenceGraphApproximation4

/-! Exact geometric reference weak domains in the ORIGINAL H1/L2 spaces.
No approximation, lower estimate, H1 regularity, or Fredholm premise is supplied.
The fixed finite chart partition defines the already constructed H1 norm. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.ReferenceH1Domain4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 HermitianScalarMultiplier
open ChartCoefficients4 ChartCoefficientExtension4 ChartWeightedDistribution4
open ChartCutoffCompatibility4 ChartFormalTranspose4 FirstOrderGraphMollification
open WeightedFirstOrderDistribution CoefficientExtension BundleDiracComposition4 WeakDirac4
open scoped Manifold ContDiff Topology ENNReal
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance realPositive : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
private local instance realNegative : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


open LocalReferenceAssembly4 FiniteGraphAssembly4 GeometricFredholm4 H1Dirac4 VariationWeitzenbock4
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))


open HermitianSectionH1 ReferenceGraphApproximation4

set_option backward.isDefEq.respectTransparency false in
/-- Every actual negative reference weak pair has a UNIQUE lift in the ORIGINAL
H1 completion, with the original bounded Dirac output. Smooth graph approximation
and the uniform lower estimate are produced from geometry, not supplied. -/
theorem exists_unique_negative_referenceH1_lift
    (u : NegativeL2Space C g) (f : PositiveL2Space C g)
    (huf : (u,f) ∈ minusTransposeGraph (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq)) :
    ∃! v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      inclusion I g ρ a b ha hb v = u ∧
      negativeH1Dirac C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) ρ a b ha hb v = f := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  obtain ⟨s,hs,hDs⟩ := negative_reference_graph_approximation g q hm hq u f huf
  obtain ⟨K,_,hminus⟩ := DiracPeetre4.exists_reference_H1_Peetre g q hm hq ρ a b ha hb
  have hlower (t : NegativeSmoothL2 C g) :
      ‖smoothEmbeddingH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb t‖ ≤
        K * (‖negativeTestOperator A g q hm R t‖ + ‖t‖) := by
    have h := hminus (smoothEmbeddingH1 I g ρ a b ha hb t)
    simpa only [negativeH1Dirac_smooth, inclusion_smoothEmbedding, LinearIsometry.norm_map] using h
  exact WeakGraphCompletion4.exists_unique_negativeH1_lift C A g q hm R ρ a b ha hb
    (negativeH1Dirac C A g q hm R ρ a b ha hb)
    (negativeH1Dirac_smooth C A g q hm R ρ a b ha hb)
    K K.property hlower s u f hs hDs

set_option backward.isDefEq.respectTransparency false in
/-- Exact equality of the actual negative reference maximal weak graph and the
graph of its ORIGINAL H1 realization through the faithful original inclusion. -/
theorem mem_negative_reference_graph_iff_H1
    (u : NegativeL2Space C g) (f : PositiveL2Space C g) :
    (u,f) ∈ minusTransposeGraph (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ↔
    ∃ v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      inclusion I g ρ a b ha hb v = u ∧
      negativeH1Dirac C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) ρ a b ha hb v = f := by
  constructor
  · intro huf
    obtain ⟨v,hv,_⟩ := exists_unique_negative_referenceH1_lift g q hm hq ρ a b ha hb u f huf
    exact ⟨v,hv⟩
  · rintro ⟨v,hu,hf⟩
    rw [←hu,←hf]
    exact negativeH1Dirac_reference_mem_graph C g q hm ρ a b ha hb hq v

set_option backward.isDefEq.respectTransparency false in
/-- Every actual positive reference weak pair has a UNIQUE lift in the ORIGINAL
H1 completion, with the original bounded Dirac output. Smooth graph approximation
and the uniform lower estimate are produced from geometry, not supplied. -/
theorem exists_unique_positive_referenceH1_lift
    (u : PositiveL2Space C g) (f : NegativeL2Space C g)
    (huf : (u,f) ∈ plusTransposeGraph (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq)) :
    ∃! v : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      inclusion I g ρ a b ha hb v = u ∧
      positiveH1Dirac C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) ρ a b ha hb v = f := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  obtain ⟨s,hs,hDs⟩ := positive_reference_graph_approximation g q hm hq u f huf
  obtain ⟨K,hplus,_⟩ := DiracPeetre4.exists_reference_H1_Peetre g q hm hq ρ a b ha hb
  have hlower (t : PositiveSmoothL2 C g) :
      ‖smoothEmbeddingH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb t‖ ≤
        K * (‖positiveTestOperator A g q hm R t‖ + ‖t‖) := by
    have h := hplus (smoothEmbeddingH1 I g ρ a b ha hb t)
    simpa only [positiveH1Dirac_smooth, inclusion_smoothEmbedding, LinearIsometry.norm_map] using h
  exact WeakGraphCompletion4.exists_unique_positiveH1_lift C A g q hm R ρ a b ha hb
    (positiveH1Dirac C A g q hm R ρ a b ha hb)
    (positiveH1Dirac_smooth C A g q hm R ρ a b ha hb)
    K K.property hlower s u f hs hDs

set_option backward.isDefEq.respectTransparency false in
/-- Exact equality of the actual positive reference maximal weak graph and the
graph of its ORIGINAL H1 realization through the faithful original inclusion. -/
theorem mem_positive_reference_graph_iff_H1
    (u : PositiveL2Space C g) (f : NegativeL2Space C g) :
    (u,f) ∈ plusTransposeGraph (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ↔
    ∃ v : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      inclusion I g ρ a b ha hb v = u ∧
      positiveH1Dirac C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) ρ a b ha hb v = f := by
  constructor
  · intro huf
    obtain ⟨v,hv,_⟩ := exists_unique_positive_referenceH1_lift g q hm hq ρ a b ha hb u f huf
    exact ⟨v,hv⟩
  · rintro ⟨v,hu,hf⟩
    rw [←hu,←hf]
    exact positiveH1Dirac_reference_mem_graph C g q hm ρ a b ha hb hq v


end IndexTheory.Index.Spin4.ReferenceH1Domain4
