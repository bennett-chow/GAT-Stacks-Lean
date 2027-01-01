import IndexTheory.Index.SpinorQuadraticAmbientSelection4
import Lean
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
-- This syntax resolves the exact numeric private Name from the frozen donor.
-- It must be retargeted if that donor is renamed during any later promotion.
macro "quadraticOriginalDict%" n:ident : term => do
  let base := Lean.Name.num `_private.IndexTheory.Index.SpinorQuadraticH3Completion4 0
  let full := base ++ `IndexTheory.Index.Spin4.QuadraticH3Completion4 ++ n.getId
  return Lean.mkIdent full


namespace IndexTheory.Index.Spin4.QuadraticAmbientStructure4
open QuadraticH3Completion4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open MetricComplexTwoForm4 QuadraticPolarization4 QuadraticSmoothSection4
open HermitianSectionChartL2 HermitianSectionL2 WeakDirac4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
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

/-- Exact inherited structure used by the frozen ambient completion.
The private donor name is a pinned elaboration dependency, not a new norm. -/
abbrev inputNormedAddCommGroup :=
  (quadraticOriginalDict% inputNormedAddCommGroup) g ρ a b ha hb

/-- Exact original real scalar restriction used by the frozen completion. -/
abbrev inputRealNormedSpace :=
  (quadraticOriginalDict% inputRealNormedSpace) g ρ a b ha hb

/-- Exact inherited metric C6 H3 normed group used by the frozen completion. -/
abbrev outputNormedAddCommGroup :=
  (quadraticOriginalDict% outputNormedAddCommGroup) g ρ a b ha hb

/-- Exact real scalar restriction on the original metric C6 H3. -/
abbrev outputRealNormedSpace :=
  (quadraticOriginalDict% outputRealNormedSpace) g ρ a b ha hb

/-- Continuity of an actual selected polarization slice, with the original
stored topologies inferred directly from the completed linear map. -/
abbrev polarizationH3_continuous_right
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  (QuadraticAmbientSelection4.polarizationH3 (C := C) g q hm hq ρ a b ha hb u).continuous

end IndexTheory.Index.Spin4.QuadraticAmbientStructure4
