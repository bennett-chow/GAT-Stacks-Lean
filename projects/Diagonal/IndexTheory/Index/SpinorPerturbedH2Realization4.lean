import IndexTheory.Index.SpinorH2Realization4
import IndexTheory.Index.SpinorPerturbedH2Domain4
import IndexTheory.Index.SpinorReferenceH2Domain4
import IndexTheory.Index.SpinorReferenceGraphApproximation4
import IndexTheory.Index.FredholmRealizationComparison
import Mathlib.Tactic.Linter

/-! Named actual H2-to-original-H1 Dirac operators and comparison with the
original H1-to-L2 realization for every fixed genuine smooth determinant
perturbation. Actual inhomogeneous weak H2 gain supplies the comparison premise.
No numerical index formula, rough connection or parameter continuity theorem is used. -/
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.Spin4.PerturbedH2Realization4
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH1 WeakDirac4 H1Dirac4 H2DiracExtension4
open BundleDiracComposition4 ReferenceH2Domain4 H2Realization4
open VariationWeitzenbock4 PerturbedH2Domain4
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

/-- Genuine inhomogeneous regularity for a fixed smooth determinant perturbation,
on the literal original H1 domain and original H1 right-hand side. -/
theorem positive_perturbed_inhomogeneous_regularity
    (β : SmoothRealOneForm (I := I) (M := M))
    (u : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (f : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (hD : positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u = inclusion I g ρ a b ha hb f) :
    u ∈ (HermitianSectionH2.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb).range := by
  have hgraph := positiveH1Dirac_perturbed_mem_graph C g q hm ρ a b ha hb hq β u
  dsimp only at hgraph
  rw [hD] at hgraph
  have hlift := exists_unique_positive_perturbedH2_lift (C := C)
    g q hm hq β ρ a b ha hb (inclusion I g ρ a b ha hb u) f hgraph
  obtain ⟨v,⟨hvi,_⟩,_⟩ := hlift
  exact ⟨v,inclusion_injective I g ρ a b ha hb hvi⟩

/-- Genuine inhomogeneous regularity for a fixed smooth determinant perturbation,
on the literal original H1 domain and original H1 right-hand side. -/
theorem negative_perturbed_inhomogeneous_regularity
    (β : SmoothRealOneForm (I := I) (M := M))
    (u : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb)
    (f : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (hD : negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb u = inclusion I g ρ a b ha hb f) :
    u ∈ (HermitianSectionH2.toH1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb).range := by
  have hgraph := negativeH1Dirac_perturbed_mem_graph C g q hm ρ a b ha hb hq β u
  dsimp only at hgraph
  rw [hD] at hgraph
  have hlift := exists_unique_negative_perturbedH2_lift (C := C)
    g q hm hq β ρ a b ha hb (inclusion I g ρ a b ha hb u) f hgraph
  obtain ⟨v,⟨hvi,_⟩,_⟩ := hlift
  exact ⟨v,inclusion_injective I g ρ a b ha hb hvi⟩

set_option backward.isDefEq.respectTransparency false in
/-- Each fixed smooth determinant perturbation is genuinely Fredholm on the
SAME H2→oldH1 spaces. Its analytic complex index is the index of the SAME
perturbed H1 map and consequently the fixed reference H1 index. -/
theorem perturbed_H2_fredholm_and_index
    (β : SmoothRealOneForm (I := I) (M := M)) :
    let Aβ := perturbedGeometricForms g q hm hq β
    let Rβ := perturbedGeometricForms_regularity g q hm hq β
    let D2 := positiveH2Dirac C Aβ g q hm hq Rβ ρ a b ha hb
    let D1 := positiveH1Dirac C Aβ g q hm Rβ ρ a b ha hb
    let D0 := positiveH1Dirac C (geometricForms g q hm hq) g q hm
      (geometricForms_regularity g q hm hq) ρ a b ha hb
    D2.IsFredholm ∧ D2.toLinearMap.index = D1.toLinearMap.index ∧
      D2.toLinearMap.index = D0.toLinearMap.index := by
  let Aβ := perturbedGeometricForms g q hm hq β
  let Rβ := perturbedGeometricForms_regularity g q hm hq β
  let D2 := positiveH2Dirac C Aβ g q hm hq Rβ ρ a b ha hb
  let D1 := positiveH1Dirac C Aβ g q hm Rβ ρ a b ha hb
  let jE := HermitianSectionH2.toH1 (F := positiveSpinors) (V := C.positiveCore.Fiber)
    I g ρ a b ha hb
  let jF := inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
  let : NormedSpace ℂ (HermitianSectionH2.H2 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) := inferInstance
  let : CompleteSpace (HermitianSectionH2.H2 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
    HermitianSectionH2.h2Complete I g ρ a b ha hb
  let : CompleteSpace (H1 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb) := HermitianSectionH1.h1Complete I g ρ a b ha hb
  have hc : ∀ v, D1 (jE v) = jF (D2 v) :=
    fun v => (positiveH2Dirac_inclusion C Aβ g q hm hq Rβ ρ a b ha hb v).symm
  have hreg : ∀ u f, D1 u = jF f → u ∈ jE.range :=
    positive_perturbed_inhomogeneous_regularity C g q hm hq ρ a b ha hb β
  have hbase := ReferenceGraphApproximation4.all_smooth_variations_fredholm_same_index
    (C := C) g q hm hq ρ a b ha hb β
  have hD1 : D1.IsFredholm := hbase.1
  have hjE : Function.Injective jE := HermitianSectionH2.toH1_injective I g ρ a b ha hb
  have hjF : Function.Injective jF := inclusion_injective I g ρ a b ha hb
  have hdense : DenseRange jF := denseRange_inclusion I g ρ a b ha hb
  have hi := RealizationComparison.index_eq D2 D1 jE jF hc hjE hjF hreg hD1 hdense
  exact ⟨RealizationComparison.isFredholm D2 D1 jE jF hc hjE hjF hreg hD1 hdense,
    hi, hi.trans hbase.2⟩

end IndexTheory.Index.Spin4.PerturbedH2Realization4
#lint- only unusedArguments simpNF synTaut
