import IndexTheory.Index.SpinorH4Realization4
import IndexTheory.Index.SpinorReferenceH4Domain4
import IndexTheory.Index.SpinorPerturbedH4Domain4
import IndexTheory.Index.SpinorReferenceGraphApproximation4
import IndexTheory.Index.FredholmRealizationComparison

noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.H4FredholmRealization4
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH3 WeakDirac4 H1Dirac4 H4Dirac4
open BundleDiracComposition4 VariationWeitzenbock4 H4Realization4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private theorem compare_full {Es Fs Eh Fh : Type*}
    [NormedAddCommGroup Es] [NormedSpace ℂ Es]
    [NormedAddCommGroup Fs] [NormedSpace ℂ Fs]
    [NormedAddCommGroup Eh] [NormedSpace ℂ Eh]
    [NormedAddCommGroup Fh] [NormedSpace ℂ Fh]
    [CompleteSpace Es] [CompleteSpace Fs]
    (Ds : Es →L[ℂ] Fs) (Dh : Eh →L[ℂ] Fh)
    (jE : Es →L[ℂ] Eh) (jF : Fs →L[ℂ] Fh)
    (hc : ∀ v, Dh (jE v) = jF (Ds v))
    (hjE : Function.Injective jE) (hjF : Function.Injective jF)
    (hreg : ∀ u f, Dh u = jF f → u ∈ jE.range)
    (hDh : Dh.IsFredholm) (hdense : DenseRange jF) :
    Ds.IsFredholm ∧ Ds.toLinearMap.index = Dh.toLinearMap.index :=
  ⟨RealizationComparison.isFredholm Ds Dh jE jF hc hjE hjF hreg hDh hdense,
    RealizationComparison.index_eq Ds Dh jE jF hc hjE hjF hreg hDh hdense⟩

private theorem graph_second_transport {X Y : Type*} (G : Set (X × Y))
    (x : X) {y z : Y} (hy : y = z) (h : (x,y) ∈ G) : (x,z) ∈ G :=
  (congrArg (fun w => (x,w) ∈ G) hy).mp h

private theorem range_of_unique_pair {V X : Type*} (j : V → X) (x : X)
    (A B : V → Prop) (h : ∃! v, A v ∧ B v)
    (hj : ∀ v, A v → j v = x) : ∃ v, j v = x := by
  obtain ⟨v,⟨hv,_⟩,_⟩ := h
  exact ⟨v,hj v hv⟩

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
private local instance positiveH4NormedSpace :
    NormedSpace ℂ (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  (HermitianSectionH4.h4InnerProductSpace (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).toNormedSpace
private local instance negativeH3NormedSpace :
    NormedSpace ℂ (HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
  (HermitianSectionH3.h3InnerProductSpace (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).toNormedSpace



/-- The genuine reference weak H4 gain supplies the original-H1
inhomogeneous regularity premise of direct H4/H1 realization comparison. -/
private theorem positive_reference_inhomogeneous_regularity
    (u : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hD : positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb u =
        HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) :
    u ∈ (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).range := by
  have hall := ReferenceH4Domain4.exists_reference_H4_Peetre_lifts (C := C) g q hm hq ρ a b ha hb
  obtain ⟨K,hK,hp,hn⟩ := hall
  have hgraph : (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u,
      positiveH1Dirac C (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) ρ a b ha hb u) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) :=
    positiveH1Dirac_reference_mem_graph C g q hm ρ a b ha hb hq u
  have hgraph := graph_second_transport _ _ hD hgraph
  have hlift := hp (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) f hgraph
  exact range_of_unique_pair _ u _ _ hlift
    (fun v hvi => HermitianSectionH1.inclusion_injective
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb hvi)

/-- The genuine perturbed weak H4 gain supplies the original-H1
inhomogeneous regularity premise of direct H4/H1 realization comparison. -/
private theorem positive_perturbed_inhomogeneous_regularity
    (β : SmoothRealOneForm (I := I) (M := M))
    (u : HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hD : positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u =
        HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb f) :
    u ∈ (HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).range := by
  have hall := PerturbedH4Domain4.exists_perturbed_H4_Peetre_lifts (C := C) g q hm hq β ρ a b ha hb
  obtain ⟨K,hK,hp,hn⟩ := hall
  have hgraph : (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u,
      positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u) ∈
      plusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) :=
    positiveH1Dirac_perturbed_mem_graph C g q hm ρ a b ha hb hq β u
  have hgraph := graph_second_transport _ _ hD hgraph
  have hlift := hp (HermitianSectionH1.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb u) f hgraph
  exact range_of_unique_pair _ u _ _ hlift
    (fun v hvi => HermitianSectionH1.inclusion_injective
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb hvi)


/-- Direct comparison with the original H1 map proves actual positive H4
Fredholmness and preserves the same reference complex analytic index.
The H3 Fredholm theorem is not a premise. -/
theorem reference_H4_fredholm_and_index :
    let D4 := positiveH4Dirac C (geometricForms g q hm hq) g q hm hq (geometricForms_regularity g q hm hq) ρ a b ha hb
    let Dref := positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb
    D4.IsFredholm ∧ D4.toLinearMap.index = Dref.toLinearMap.index := by
  let A0 := geometricForms g q hm hq
  let R0 := geometricForms_regularity g q hm hq
  let D4 := positiveH4Dirac C A0 g q hm hq R0 ρ a b ha hb
  let D1 := positiveH1Dirac C A0 g q hm R0 ρ a b ha hb
  let jE := HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let jF := HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let : CompleteSpace (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
    HermitianSectionH4.h4Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let : CompleteSpace (H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
    HermitianSectionH3.h3Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hc : ∀ v, D1 (jE v) = jF (D4 v) :=
    fun v => (positiveH4Dirac_inclusion C A0 g q hm hq R0 ρ a b ha hb v).symm
  have hreg : ∀ u f, D1 u = jF f → u ∈ jE.range :=
    positive_reference_inhomogeneous_regularity C g q hm hq ρ a b ha hb
  have hbase := ReferenceGraphApproximation4.reference_fredholm_and_index (C := C) g q hm hq ρ a b ha hb
  have hD1 : D1.IsFredholm := hbase.1
  have hjE : Function.Injective jE := HermitianSectionH4.toH1_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  have hjF : Function.Injective jF := HermitianSectionH3.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hdense : DenseRange jF := HermitianSectionH3.denseRange_inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hcompare := @compare_full
    (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (L2Space (F := negativeSpinors) (V := C.negativeCore.Fiber) I (riemannianVolumeMeasure I M g))
    _ (HermitianSectionH4.h4InnerProductSpace (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).toNormedSpace
    _ (HermitianSectionH3.h3InnerProductSpace (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).toNormedSpace
    _ _ _ _ _ _ D4 D1 jE jF hc hjE hjF hreg hD1 hdense
  exact hcompare

/-- Direct comparison with the original H1 map proves actual positive H4
Fredholmness and preserves the same reference complex analytic index.
The H3 Fredholm theorem is not a premise. -/
theorem perturbed_H4_fredholm_and_index
    (β : SmoothRealOneForm (I := I) (M := M)) :
    let D4 := positiveH4Dirac C (perturbedGeometricForms g q hm hq β) g q hm hq (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb
    let Dref := positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb
    D4.IsFredholm ∧ D4.toLinearMap.index = Dref.toLinearMap.index := by
  let A0 := perturbedGeometricForms g q hm hq β
  let R0 := perturbedGeometricForms_regularity g q hm hq β
  let D4 := positiveH4Dirac C A0 g q hm hq R0 ρ a b ha hb
  let D1 := positiveH1Dirac C A0 g q hm R0 ρ a b ha hb
  let jE := HermitianSectionH4.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let jF := HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let : CompleteSpace (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
    HermitianSectionH4.h4Complete (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  let : CompleteSpace (H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb) :=
    HermitianSectionH3.h3Complete (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hc : ∀ v, D1 (jE v) = jF (D4 v) :=
    fun v => (positiveH4Dirac_inclusion C A0 g q hm hq R0 ρ a b ha hb v).symm
  have hreg : ∀ u f, D1 u = jF f → u ∈ jE.range :=
    positive_perturbed_inhomogeneous_regularity C g q hm hq ρ a b ha hb β
  have hbase := ReferenceGraphApproximation4.all_smooth_variations_fredholm_same_index (C := C) g q hm hq ρ a b ha hb β
  have hD1 : D1.IsFredholm := hbase.1
  have hjE : Function.Injective jE := HermitianSectionH4.toH1_injective (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
  have hjF : Function.Injective jF := HermitianSectionH3.inclusion_injective (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hdense : DenseRange jF := HermitianSectionH3.denseRange_inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  have hcompare := @compare_full
    (HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (HermitianSectionH1.H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (L2Space (F := negativeSpinors) (V := C.negativeCore.Fiber) I (riemannianVolumeMeasure I M g))
    _ (HermitianSectionH4.h4InnerProductSpace (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb).toNormedSpace
    _ (HermitianSectionH3.h3InnerProductSpace (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).toNormedSpace
    _ _ _ _ _ _ D4 D1 jE jF hc hjE hjF hreg hD1 hdense
  exact ⟨hcompare.1,hcompare.2.trans hbase.2⟩

end IndexTheory.Index.Spin4.H4FredholmRealization4
