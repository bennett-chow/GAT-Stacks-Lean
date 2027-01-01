import IndexTheory.Index.SpinorReferenceH3Domain4
import IndexTheory.Index.SpinorPerturbedH3Domain4

noncomputable section
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.H3InhomogeneousRegularity4
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH1 WeakDirac4 H1Dirac4
open BundleDiracComposition4 ReferenceH3Domain4 PerturbedH3Domain4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} (C : SpinCCocycle4 I M ι)
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (R : SpinCFrameRegularity4 A g q) [SigmaCompactSpace M] [BoundarylessManifold I M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-! Direct original-H1 inhomogeneous regularity for the actual H3 comparison.
The separate H3 upper operator is not a premise. -/

/-- The genuine reference weak H3 gain supplies the original-H1
inhomogeneous regularity premise of direct H3/H1 realization comparison. -/
theorem positive_reference_inhomogeneous_regularity
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hD : positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb u =
        HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) :
    u ∈ (HermitianSectionH3.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).range := by
  have hall := ReferenceH3Domain4.exists_reference_H3_Peetre_lifts (C := C) g q hm hq ρ a b ha hb
  obtain ⟨K,hK,hp,hn⟩ := hall
  have hgraph : (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u,
      positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) ρ a b ha hb u) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) :=
    positiveH1Dirac_reference_mem_graph C g q hm ρ a b ha hb hq u
  rw [hD] at hgraph
  have hlift := hp (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) f hgraph
  obtain ⟨v,⟨hvi,_⟩,_⟩ := hlift
  exact ⟨v,inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb hvi⟩

/-- The genuine perturbed weak H3 gain supplies the original-H1
inhomogeneous regularity premise of direct H3/H1 realization comparison. -/
theorem positive_perturbed_inhomogeneous_regularity
    (β : SmoothRealOneForm (I := I) (M := M))
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : HermitianSectionH2.H2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hD : positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u =
        HermitianSectionH2.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) :
    u ∈ (HermitianSectionH3.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).range := by
  have hall := PerturbedH3Domain4.exists_perturbed_H3_Peetre_lifts (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨K,hK,hp,hn⟩ := hall
  have hgraph : (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u,
      positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u) ∈
      plusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) :=
    positiveH1Dirac_perturbed_mem_graph C g q hm ρ a b ha hb hq β u
  rw [hD] at hgraph
  have hlift := hp (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) f hgraph
  obtain ⟨v,⟨hvi,_⟩,_⟩ := hlift
  exact ⟨v,inclusion_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb hvi⟩

/-- The genuine reference weak H3 gain supplies the original-H1
inhomogeneous regularity premise of direct H3/H1 realization comparison. -/
theorem negative_reference_inhomogeneous_regularity
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hD : negativeH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb u =
        HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) :
    u ∈ (HermitianSectionH3.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).range := by
  have hall := ReferenceH3Domain4.exists_reference_H3_Peetre_lifts (C := C) g q hm hq ρ a b ha hb
  obtain ⟨K,hK,hp,hn⟩ := hall
  have hgraph : (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u,
      negativeH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) ρ a b ha hb u) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) :=
    negativeH1Dirac_reference_mem_graph C g q hm ρ a b ha hb hq u
  rw [hD] at hgraph
  have hlift := hn (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) f hgraph
  obtain ⟨v,⟨hvi,_⟩,_⟩ := hlift
  exact ⟨v,inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb hvi⟩

/-- The genuine perturbed weak H3 gain supplies the original-H1
inhomogeneous regularity premise of direct H3/H1 realization comparison. -/
theorem negative_perturbed_inhomogeneous_regularity
    (β : SmoothRealOneForm (I := I) (M := M))
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : HermitianSectionH2.H2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hD : negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u =
        HermitianSectionH2.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb f) :
    u ∈ (HermitianSectionH3.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).range := by
  have hall := PerturbedH3Domain4.exists_perturbed_H3_Peetre_lifts (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨K,hK,hp,hn⟩ := hall
  have hgraph : (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u,
      negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u) ∈
      minusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) :=
    negativeH1Dirac_perturbed_mem_graph C g q hm ρ a b ha hb hq β u
  rw [hD] at hgraph
  have hlift := hn (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb u) f hgraph
  obtain ⟨v,⟨hvi,_⟩,_⟩ := hlift
  exact ⟨v,inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb hvi⟩

end IndexTheory.Index.Spin4.H3InhomogeneousRegularity4
