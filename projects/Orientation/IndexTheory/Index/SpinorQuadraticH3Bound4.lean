import IndexTheory.Index.SpinorQuadraticWordBounds4
import IndexTheory.Index.MetricTwoFormH3WordReconstruction4
import IndexTheory.Index.SpinorFourthWordBounds4
import IndexTheory.Index.FiniteMixedProducts

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
namespace IndexTheory.Index.Spin4.QuadraticH3Bound4
open QuadraticWordBounds4 MetricTwoFormH3WordReconstruction4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open MetricComplexTwoForm4 QuadraticPolarization4 QuadraticSmoothSection4
open HermitianSectionChartL2 HermitianSectionL2 WeakDirac4
open FiniteWordEmbeddings OrderedWordNorm FiniteMixedProducts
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

private def sourceNorm (s : PositiveSmoothL2 C g) : ℝ :=
  ‖HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb s‖

private theorem reassociate (A K x y : ℝ) : A*(K*x*y) = (A*K)*x*y := by ring

/-- A genuine uniform H4 × H4 → H3 smooth quadratic-polarization estimate,
with the SAME defining partition and original metric two-form graph norm. -/
theorem exists_smooth_polarized_H3_bound
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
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
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : PositiveSmoothL2 C g,
      ‖HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
        I g ρ a b ha hb (polarized C g q hm hq s t)‖ ≤
          K * sourceNorm g ρ a b ha hb s * sourceNorm g ρ a b ha hb t := by
  classical
  have hall (j : J) := exists_cutoff_words_le_H4_product (C := C)
    g q hm hq ρ a b ha hb (a j) (b j) (ρ j) (ha j) (hb j)
  let K (j : J) := (hall j).choose
  have hK (j : J) : 0 ≤ K j := (hall j).choose_spec.1
  let L := ∑ j, K j
  have hL : 0 ≤ L := Finset.sum_nonneg (fun j _ => hK j)
  have hrecon := exists_H3_norm_le_defining_words C g ρ a b ha hb
  let A := hrecon.choose
  have hA := hrecon.choose_spec.1
  refine ⟨A*L,mul_nonneg hA hL,?_⟩
  intro s t
  have hw (j : J) : WordL2Bound 3
      (chartCoordinatesLinear I (a j) (b j) (ρ j) (polarized C g q hm hq s t))
      (L*sourceNorm g ρ a b ha hb s*sourceNorm g ρ a b ha hb t) := by
    intro r hr α
    have h := ((hall j).choose_spec.2 s t r hr α).2
    have hKL : K j ≤ L := Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ j)
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKL (norm_nonneg _)) (norm_nonneg _))
  have h := hrecon.choose_spec.2 (polarized C g q hm hq s t)
    (L*sourceNorm g ρ a b ha hb s*sourceNorm g ρ a b ha hb t) hw
  exact h.trans_eq (reassociate A L _ _)

end IndexTheory.Index.Spin4.QuadraticH3Bound4
