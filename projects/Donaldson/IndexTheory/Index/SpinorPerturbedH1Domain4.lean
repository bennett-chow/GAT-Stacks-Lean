import IndexTheory.Index.SpinorDiracVariationCompact4
import IndexTheory.Index.SpinorReferenceH1Domain4
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.PerturbedH1Domain4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionH1 WeakDirac4 H1Dirac4
open VariationWeitzenbock4 BundleDiracComposition4
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (β : SmoothRealOneForm (I := I) (M := M))


variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open VariationCompact4

/-- The actual bounded perturbations are cross-adjoints on the SAME L2 spaces,
by original smooth density and the difference of the two genuine Green identities. -/
theorem variationL2_inner (u : PositiveL2Space C g) (v : NegativeL2Space C g) :
    inner ℂ (positiveVariationL2 g q hm hq β u) v =
      inner ℂ u (negativeVariationL2 g q hm hq β v) := by
  apply isClosed_property (denseRange_positiveSmoothEmbedding C g)
    (isClosed_eq ((positiveVariationL2 g q hm hq β).continuous.inner continuous_const)
      (continuous_id.inner continuous_const))
  intro s
  apply isClosed_property (denseRange_negativeSmoothEmbedding C g)
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (negativeVariationL2 g q hm hq β).continuous))
  intro t
  rw [positiveVariationL2_smooth,negativeVariationL2_smooth]
  simp only [positiveVariationSmooth,negativeVariationSmooth,LinearMap.sub_apply,map_sub,
    inner_sub_left,inner_sub_right,id_eq]
  rw [VariationGreen4.smoothL2_perturbed_green g q hm hq β s t,
    DiracGreen4.smoothL2_green g q hm hq s t]

/-- Exact weak-graph translation by the actual positive L2 variation. -/
theorem mem_perturbed_plus_iff_reference
    (u : PositiveL2Space C g) (f : NegativeL2Space C g) :
    (u,f) ∈ plusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ↔
    (u,f - positiveVariationL2 g q hm hq β u) ∈
      plusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) := by
  rw [mem_plusTransposeGraph,mem_plusTransposeGraph]
  apply forall_congr'
  intro φ
  have hd : positiveSmoothEmbedding C g (negativeTestOperator
      (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) φ) =
      positiveSmoothEmbedding C g (negativeTestOperator (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) φ) +
        negativeVariationL2 g q hm hq β (negativeSmoothEmbedding C g φ) := by
    rw [negativeVariationL2_smooth]
    simp only [negativeVariationSmooth,LinearMap.sub_apply,map_sub]
    abel
  have hc := congrArg star (variationL2_inner g q hm hq β u (negativeSmoothEmbedding C g φ))
  have hi : inner ℂ (negativeVariationL2 g q hm hq β (negativeSmoothEmbedding C g φ)) u =
      inner ℂ (negativeSmoothEmbedding C g φ) (positiveVariationL2 g q hm hq β u) := by
    simpa only [← starRingEnd_apply,inner_conj_symm] using hc.symm
  rw [hd,inner_add_left,hi,inner_sub_right]
  constructor <;> intro h <;> linear_combination h

/-- Exact weak-graph translation by the actual negative L2 variation. -/
theorem mem_perturbed_minus_iff_reference
    (u : NegativeL2Space C g) (f : PositiveL2Space C g) :
    (u,f) ∈ minusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ↔
    (u,f - negativeVariationL2 g q hm hq β u) ∈
      minusTransposeGraph (geometricForms g q hm hq) g q hm (geometricForms_regularity g q hm hq) := by
  rw [mem_minusTransposeGraph,mem_minusTransposeGraph]
  apply forall_congr'
  intro φ
  have hd : negativeSmoothEmbedding C g (positiveTestOperator
      (perturbedGeometricForms g q hm hq β) g q hm (perturbedGeometricForms_regularity g q hm hq β) φ) =
      negativeSmoothEmbedding C g (positiveTestOperator (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) φ) +
        positiveVariationL2 g q hm hq β (positiveSmoothEmbedding C g φ) := by
    rw [positiveVariationL2_smooth]
    simp only [positiveVariationSmooth,LinearMap.sub_apply,map_sub]
    abel
  rw [hd,inner_add_left,variationL2_inner,inner_sub_right]
  constructor <;> intro h <;> linear_combination h


variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))

set_option backward.isDefEq.respectTransparency false in
/-- Every fixed genuine smooth determinant perturbation has exactly the SAME
original positive H1 domain, with its own actual bounded operator. -/
theorem mem_perturbed_positive_graph_iff_H1
    (u : PositiveL2Space C g) (f : NegativeL2Space C g) :
    (u,f) ∈ plusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ↔
    ∃ v : H1 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb,
      inclusion I g ρ a b ha hb v = u ∧
      positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb v = f := by
  constructor
  · intro h
    have href := (mem_perturbed_plus_iff_reference g q hm hq β u f).mp h
    obtain ⟨v,hv,hD⟩ := (ReferenceH1Domain4.mem_positive_reference_graph_iff_H1
      g q hm hq ρ a b ha hb u (f - positiveVariationL2 g q hm hq β u)).mp href
    refine ⟨v,hv,?_⟩
    have hd := congrArg (fun T => T v) (positiveH1Dirac_difference g q hm hq β ρ a b ha hb)
    change positiveH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb v -
      positiveH1Dirac C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) ρ a b ha hb v =
      positiveVariationL2 g q hm hq β (inclusion I g ρ a b ha hb v) at hd
    rw [hv,hD] at hd
    simpa only [← add_sub_assoc,add_sub_cancel_left] using (sub_eq_iff_eq_add.mp hd)
  · rintro ⟨v,hu,hf⟩
    rw [←hu,←hf]
    exact positiveH1Dirac_perturbed_mem_graph C g q hm ρ a b ha hb hq β v

set_option backward.isDefEq.respectTransparency false in
/-- The same exact maximal-domain equality for the opposite chirality and
EVERY fixed smooth determinant perturbation, with no analytic premise. -/
theorem mem_perturbed_negative_graph_iff_H1
    (u : NegativeL2Space C g) (f : PositiveL2Space C g) :
    (u,f) ∈ minusTransposeGraph (perturbedGeometricForms g q hm hq β) g q hm
      (perturbedGeometricForms_regularity g q hm hq β) ↔
    ∃ v : H1 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb,
      inclusion I g ρ a b ha hb v = u ∧
      negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb v = f := by
  constructor
  · intro h
    have href := (mem_perturbed_minus_iff_reference g q hm hq β u f).mp h
    obtain ⟨v,hv,hD⟩ := (ReferenceH1Domain4.mem_negative_reference_graph_iff_H1
      g q hm hq ρ a b ha hb u (f - negativeVariationL2 g q hm hq β u)).mp href
    refine ⟨v,hv,?_⟩
    have hd := congrArg (fun T => T v) (negativeH1Dirac_difference g q hm hq β ρ a b ha hb)
    change negativeH1Dirac C (perturbedGeometricForms g q hm hq β) g q hm
        (perturbedGeometricForms_regularity g q hm hq β) ρ a b ha hb v -
      negativeH1Dirac C (geometricForms g q hm hq) g q hm
        (geometricForms_regularity g q hm hq) ρ a b ha hb v =
      negativeVariationL2 g q hm hq β (inclusion I g ρ a b ha hb v) at hd
    rw [hv,hD] at hd
    simpa only [← add_sub_assoc,add_sub_cancel_left] using (sub_eq_iff_eq_add.mp hd)
  · rintro ⟨v,hu,hf⟩
    rw [←hu,←hf]
    exact negativeH1Dirac_perturbed_mem_graph C g q hm ρ a b ha hb hq β v

end IndexTheory.Index.Spin4.PerturbedH1Domain4
