import IndexTheory.Index.SpinorH5GraphCompletion4
import IndexTheory.Index.SpinorReferenceH4Domain4
import IndexTheory.Index.SpinorReferenceH4GraphApproximation4
import IndexTheory.Index.SpinorSmoothH5Peetre4
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.ReferenceH5Domain4

private theorem graph_first_transport {X Y : Type*} (G : Set (X × Y))
    {x z : X} (y : Y) (hx : x = z) (h : (z,y) ∈ G) : (x,y) ∈ G :=
  (congrArg (fun w => (w,y) ∈ G) hx).mpr h

private theorem tendsto_target_transport {A X : Type*} [TopologicalSpace X]
    {l : Filter A} {f : A → X} {x y : X} (hxy : x = y)
    (h : Filter.Tendsto f l (nhds x)) : Filter.Tendsto f l (nhds y) :=
  (congrArg (fun w => Filter.Tendsto f l (nhds w)) hxy).mp h

private theorem reorder_bound (x a b d K : ℝ) (h : x ≤ K * (a + b))
    (ha : a = d) : x ≤ K * (b + d) :=
  h.trans_eq (congrArg (K * ·) ((congrArg (· + b) ha).trans (add_comm d b)))

open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionH4 HermitianSectionChartL2 WeakDirac4
open ChartCoefficients4 ChartWeightedDistribution4 ChartFormalTranspose4
open FirstOrderGraphMollification WeightedFirstOrderDistribution BundleDiracComposition4
open H1Dirac4 H5GraphCompletion4 ReferenceH4Domain4 ReferenceH4GraphApproximation4 SmoothH5Peetre4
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


set_option maxHeartbeats 3000000 in
private theorem positive_reference_H5_lift_of_lower
    (K : ℝ) (hK : 0 ≤ K)
    (hlow : ∀ t : PositiveSmoothL2 C g,
      ‖HermitianSectionH5.smoothEmbeddingH5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb t‖ ≤ K *
        (‖smoothEmbeddingH4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
          (positiveTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) t)‖ + ‖t‖))
    (u : PositiveL2Space C g)
    (f : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (huf : (u,HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)) :
    ∃! v : HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v = u ∧
      positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)
        ρ a b ha hb (HermitianSectionH5.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v) = HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f ∧
      ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have previous := ReferenceH4Domain4.exists_reference_H4_Peetre_lifts (C := C) g q hm hq ρ a b ha hb
  obtain ⟨K0,hK0,hp0,hn0⟩ := previous
  have hlift := hp0 u
    (HermitianSectionH4.toH3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) huf
  obtain ⟨u4,⟨hui,_⟩,_⟩ := hlift
  have hgraph : (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u4,HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) ∈
      plusTransposeGraph A g q hm R := graph_first_transport _ _ hui huf
  have happrox := positive_reference_h4_graph_approximation (C := C) g q hm hq ρ a b ha hb u4 f hgraph
  obtain ⟨s,hs,hDs⟩ := happrox
  have hulim := ((HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).continuous.tendsto u4).comp hs
  change Tendsto (fun n => positiveSmoothEmbedding C g (s n)) atTop
    (𝓝 (HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u4)) at hulim
  have hvalue := tendsto_target_transport hui hulim
  have hcomplete := exists_unique_positiveH5_lift_of_smooth_graph
    (C := C) A g q hm R ρ a b ha hb
    K hK hlow s u f hvalue hDs
  exact hcomplete

set_option maxHeartbeats 3000000 in
private theorem negative_reference_H5_lift_of_lower
    (K : ℝ) (hK : 0 ≤ K)
    (hlow : ∀ t : NegativeSmoothL2 C g,
      ‖HermitianSectionH5.smoothEmbeddingH5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb t‖ ≤ K *
        (‖smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
          (negativeTestOperator (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) t)‖ + ‖t‖))
    (u : NegativeL2Space C g)
    (f : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (huf : (u,HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)) :
    ∃! v : HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v = u ∧
      negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq)
        ρ a b ha hb (HermitianSectionH5.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v) = HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f ∧
      ‖v‖ ≤ K * (‖f‖ + ‖u‖) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have previous := ReferenceH4Domain4.exists_reference_H4_Peetre_lifts (C := C) g q hm hq ρ a b ha hb
  obtain ⟨K0,hK0,hp0,hn0⟩ := previous
  have hlift := hn0 u
    (HermitianSectionH4.toH3 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) huf
  obtain ⟨u4,⟨hui,_⟩,_⟩ := hlift
  have hgraph : (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u4,HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈
      minusTransposeGraph A g q hm R := graph_first_transport _ _ hui huf
  have happrox := negative_reference_h4_graph_approximation (C := C) g q hm hq ρ a b ha hb u4 f hgraph
  obtain ⟨s,hs,hDs⟩ := happrox
  have hulim := ((HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).continuous.tendsto u4).comp hs
  change Tendsto (fun n => negativeSmoothEmbedding C g (s n)) atTop
    (𝓝 (HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u4)) at hulim
  have hvalue := tendsto_target_transport hui hulim
  have hcomplete := exists_unique_negativeH5_lift_of_smooth_graph
    (C := C) A g q hm R ρ a b ha hb
    K hK hlow s u f hvalue hDs
  exact hcomplete

set_option maxHeartbeats 3000000 in
/-- The actual weak H5 gain, uniformly for BOTH reference chiralities.
One constant is chosen before all original L2 weak solutions and original H4
right-hand sides. Geometry produces the smooth lower estimate and stronger
original-H4 graph sequence; completeness constructs the minimal H5 lift.
No approximation, elliptic estimate or higher realization is a premise. -/
theorem exists_reference_H5_Peetre_lifts :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ (u : PositiveL2Space C g)
        (f : H4 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb),
        (u,HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) ∈ plusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) →
        ∃! v : HermitianSectionH5.H5 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
          HermitianSectionH5.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v = u ∧
          positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) ρ a b ha hb (HermitianSectionH5.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb v) =
            HermitianSectionH4.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖)) ∧
      (∀ (u : NegativeL2Space C g)
        (f : H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
        (u,HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) ∈ minusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) →
        ∃! v : HermitianSectionH5.H5 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
          HermitianSectionH5.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v = u ∧
          negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) ρ a b ha hb (HermitianSectionH5.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb v) =
            HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f ∧ ‖v‖ ≤ K * (‖f‖ + ‖u‖)) := by
  let A := geometricForms g q hm hq
  let R := geometricForms_regularity g q hm hq
  have lower := simultaneous_reference_smooth_H5_Peetre (C := C) g q hm hq ρ a b ha hb
  obtain ⟨K,hK,hp,hn⟩ := lower
  refine ⟨K,hK,?_,?_⟩
  · intro u f huf
    exact positive_reference_H5_lift_of_lower g q hm hq ρ a b ha hb K hK
      (fun t => reorder_bound _ _ _ _ K (hp t)
        ((positiveSmoothEmbedding C g).norm_map t)) u f huf
  · intro u f huf
    exact negative_reference_H5_lift_of_lower g q hm hq ρ a b ha hb K hK
      (fun t => reorder_bound _ _ _ _ K (hn t)
        ((negativeSmoothEmbedding C g).norm_map t)) u f huf

end IndexTheory.Index.Spin4.ReferenceH5Domain4

#lint- only unusedArguments simpNF synTaut
