import IndexTheory.Index.SpinorH2GraphCompletion4
import IndexTheory.Index.SpinorReferenceH1Domain4
import IndexTheory.Index.SpinorReferenceH1GraphApproximation4
import IndexTheory.Index.SpinorSmoothH2Peetre4

noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.ReferenceH2Domain4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2 WeakDirac4
open ChartCoefficients4 ChartWeightedDistribution4 ChartFormalTranspose4
open FirstOrderGraphMollification WeightedFirstOrderDistribution BundleDiracComposition4
open H1Dirac4 H2GraphCompletion4 ReferenceH1Domain4 ReferenceH1GraphApproximation4 SmoothH2Peetre4
open scoped Manifold ContDiff Topology ENNReal
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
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
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


set_option maxHeartbeats 16000000 in
private theorem positive_reference_H2_lift_of_lower
    (K : ℝ) (hK : 0 ≤ K)
    (hlow : ∀ t : PositiveSmoothL2 C g,
      ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb t‖ ≤ K *
        (‖smoothEmbeddingH1 I g ρ a b ha hb
          (positiveTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) t)‖ + ‖t‖))
    (u : PositiveL2Space C g)
    (f : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (u,inclusion I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)) :
    ∃! v : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
      positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)
        ρ a b ha hb (HermitianSectionH2.toH1 I g ρ a b ha hb v) = inclusion I g ρ a b ha hb f ∧
      ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have hlift := exists_unique_positive_referenceH1_lift (C := C) g q hm hq ρ a b ha hb
    u (inclusion I g ρ a b ha hb f) huf
  obtain ⟨u1,⟨hui,_⟩,_⟩ := hlift
  have hgraph : (inclusion I g ρ a b ha hb u1,inclusion I g ρ a b ha hb f) ∈
      plusTransposeGraph A g q hm R := by rwa [hui]
  have happrox := positive_reference_h1_graph_approximation (C := C) g q hm hq ρ a b ha hb u1 f hgraph
  obtain ⟨s,hs,hDs⟩ := happrox
  have hulim := ((inclusion I g ρ a b ha hb).continuous.tendsto u1).comp hs
  apply exists_unique_positiveH2_lift_of_smooth_graph A g q hm R ρ a b ha hb
    K hK hlow s u f ?_ hDs
  change Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop
    (𝓝 (inclusion I g ρ a b ha hb u1)) at hulim
  rwa [hui] at hulim

set_option maxHeartbeats 16000000 in
private theorem negative_reference_H2_lift_of_lower
    (K : ℝ) (hK : 0 ≤ K)
    (hlow : ∀ t : NegativeSmoothL2 C g,
      ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb t‖ ≤ K *
        (‖smoothEmbeddingH1 I g ρ a b ha hb
          (negativeTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) t)‖ + ‖t‖))
    (u : NegativeL2Space C g)
    (f : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (u,inclusion I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)) :
    ∃! v : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
      negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)
        ρ a b ha hb (HermitianSectionH2.toH1 I g ρ a b ha hb v) = inclusion I g ρ a b ha hb f ∧
      ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have hlift := exists_unique_negative_referenceH1_lift (C := C) g q hm hq ρ a b ha hb
    u (inclusion I g ρ a b ha hb f) huf
  obtain ⟨u1,⟨hui,_⟩,_⟩ := hlift
  have hgraph : (inclusion I g ρ a b ha hb u1,inclusion I g ρ a b ha hb f) ∈
      minusTransposeGraph A g q hm R := by rwa [hui]
  have happrox := negative_reference_h1_graph_approximation (C := C) g q hm hq ρ a b ha hb u1 f hgraph
  obtain ⟨s,hs,hDs⟩ := happrox
  have hulim := ((inclusion I g ρ a b ha hb).continuous.tendsto u1).comp hs
  apply exists_unique_negativeH2_lift_of_smooth_graph A g q hm R ρ a b ha hb
    K hK hlow s u f ?_ hDs
  change Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop
    (𝓝 (inclusion I g ρ a b ha hb u1)) at hulim
  rwa [hui] at hulim

set_option maxHeartbeats 16000000 in
/-- The FIRST actual weak H2 gain, uniformly for BOTH reference chiralities.
One constant is chosen before all original L2 weak solutions and original H1
right-hand sides. Geometry produces the smooth lower estimate and stronger
original-H1 graph sequence; completeness constructs the minimal H2 lift.
No approximation, elliptic estimate or higher realization is a premise. -/
theorem exists_reference_H2_Peetre_lifts :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ (u : PositiveL2Space C g)
        (f : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb),
        (u,inclusion I g ρ a b ha hb f) ∈ plusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) →
        ∃! v : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
          HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
          positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) ρ a b ha hb (HermitianSectionH2.toH1 I g ρ a b ha hb v) =
            inclusion I g ρ a b ha hb f ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖)) ∧
      (∀ (u : NegativeL2Space C g)
        (f : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
        (u,inclusion I g ρ a b ha hb f) ∈ minusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) →
        ∃! v : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
          HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
          negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) ρ a b ha hb (HermitianSectionH2.toH1 I g ρ a b ha hb v) =
            inclusion I g ρ a b ha hb f ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖)) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have lower :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ s : PositiveSmoothL2 C g,
        ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ B *
          (‖positiveSmoothEmbedding C g s‖ +
            ‖smoothEmbeddingH1 I g ρ a b ha hb (positiveTestOperator A g q hm R s)‖)) ∧
      (∀ s : NegativeSmoothL2 C g,
        ‖HermitianSectionH2.smoothEmbeddingH2 I g ρ a b ha hb s‖ ≤ B *
          (‖negativeSmoothEmbedding C g s‖ +
            ‖smoothEmbeddingH1 I g ρ a b ha hb (negativeTestOperator A g q hm R s)‖)) :=
    simultaneous_reference_smooth_H2_Peetre (C := C) g q hm hq ρ a b ha hb
  obtain ⟨K,hK,hp,hn⟩ := lower
  refine ⟨K,hK,?_,?_⟩
  · intro u f huf
    apply positive_reference_H2_lift_of_lower g q hm hq ρ a b ha hb K hK ?_ u f huf
    intro t
    simpa only [LinearIsometry.norm_map,add_comm] using hp t
  · intro u f huf
    apply negative_reference_H2_lift_of_lower g q hm hq ρ a b ha hb K hK ?_ u f huf
    intro t
    simpa only [LinearIsometry.norm_map,add_comm] using hn t

set_option maxHeartbeats 10000000 in
/-- Every actual reference weak solution with original H1 RHS has a unique
lift in the faithful minimal H2 over the unchanged original H1. -/
theorem exists_unique_positive_referenceH2_lift
    (u : PositiveL2Space C g)
    (f : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (u,inclusion I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)) :
    ∃! v : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
      positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)
        ρ a b ha hb (HermitianSectionH2.toH1 I g ρ a b ha hb v) = inclusion I g ρ a b ha hb f := by
  have hall := exists_reference_H2_Peetre_lifts (C := C) g q hm hq ρ a b ha hb
  obtain ⟨K,hK,hp,hn⟩ := hall
  obtain ⟨v,⟨hvi,hvD,_⟩,_⟩ := hp u f huf
  exact ⟨v,⟨hvi,hvD⟩,fun w hw =>
    HermitianSectionH2.inclusion_injective I g ρ a b ha hb (hw.1.trans hvi.symm)⟩

set_option maxHeartbeats 12000000 in
/-- The actual reference weak graph with original H1 RHS is exactly the
original H1 realization through the faithful minimal H2 projection. -/
theorem mem_positive_reference_graph_H1_rhs_iff_H2
    (u : PositiveL2Space C g)
    (f : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :
    (u,inclusion I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) ↔
    ∃ v : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
      positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)
        ρ a b ha hb (HermitianSectionH2.toH1 I g ρ a b ha hb v) = inclusion I g ρ a b ha hb f := by
  constructor
  · intro huf
    have hlift := exists_unique_positive_referenceH2_lift (C := C) g q hm hq ρ a b ha hb u f huf
    obtain ⟨v,hv,_⟩ := hlift
    exact ⟨v,hv⟩
  · rintro ⟨v,hu,hf⟩
    have hh := positiveH1Dirac_reference_mem_graph C g q hm ρ a b ha hb hq
      (HermitianSectionH2.toH1 I g ρ a b ha hb v)
    change (HermitianSectionH2.inclusion I g ρ a b ha hb v,_) ∈ _ at hh
    rwa [hu,hf] at hh

set_option maxHeartbeats 10000000 in
/-- Every actual reference weak solution with original H1 RHS has a unique
lift in the faithful minimal H2 over the unchanged original H1. -/
theorem exists_unique_negative_referenceH2_lift
    (u : NegativeL2Space C g)
    (f : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (u,inclusion I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)) :
    ∃! v : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
      negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)
        ρ a b ha hb (HermitianSectionH2.toH1 I g ρ a b ha hb v) = inclusion I g ρ a b ha hb f := by
  have hall := exists_reference_H2_Peetre_lifts (C := C) g q hm hq ρ a b ha hb
  obtain ⟨K,hK,hp,hn⟩ := hall
  obtain ⟨v,⟨hvi,hvD,_⟩,_⟩ := hn u f huf
  exact ⟨v,⟨hvi,hvD⟩,fun w hw =>
    HermitianSectionH2.inclusion_injective I g ρ a b ha hb (hw.1.trans hvi.symm)⟩

set_option maxHeartbeats 12000000 in
/-- The actual reference weak graph with original H1 RHS is exactly the
original H1 realization through the faithful minimal H2 projection. -/
theorem mem_negative_reference_graph_H1_rhs_iff_H2
    (u : NegativeL2Space C g)
    (f : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :
    (u,inclusion I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) ↔
    ∃ v : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH2.inclusion I g ρ a b ha hb v = u ∧
      negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)
        ρ a b ha hb (HermitianSectionH2.toH1 I g ρ a b ha hb v) = inclusion I g ρ a b ha hb f := by
  constructor
  · intro huf
    have hlift := exists_unique_negative_referenceH2_lift (C := C) g q hm hq ρ a b ha hb u f huf
    obtain ⟨v,hv,_⟩ := hlift
    exact ⟨v,hv⟩
  · rintro ⟨v,hu,hf⟩
    have hh := negativeH1Dirac_reference_mem_graph C g q hm ρ a b ha hb hq
      (HermitianSectionH2.toH1 I g ρ a b ha hb v)
    change (HermitianSectionH2.inclusion I g ρ a b ha hb v,_) ∈ _ at hh
    rwa [hu,hf] at hh

end IndexTheory.Index.Spin4.ReferenceH2Domain4
