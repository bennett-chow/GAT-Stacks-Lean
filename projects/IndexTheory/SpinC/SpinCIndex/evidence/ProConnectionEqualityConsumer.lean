import IndexTheory.Index.SpinorH1Dirac4

/-! Equality of the original determinant/spinor connections and both bounded
H1 Dirac maps from equality of their actual coefficients on active charts.
The H1 carriers, dense smooth embeddings and bounded extensions are the
original Pro constructions; no numerical index comparison replaces operator equality. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4 WeakDirac4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProConnectionEqualityConsumer

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ k, tsupport (ρ k) ⊆ (chartAt H (a k)).source)
  (hb : ∀ k, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (b k)))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
/-- Active determinant coefficients identify the original global line connection. -/
theorem determinantCovariantDerivative_eq_of_coefficients
    (A B : SpinCConnectionForms4 C)
    (hD : ∀ i, ∀ x ∈ C.baseSet i, A.determinantForm i x = B.determinantForm i x) :
    A.determinantCovariantDerivative = B.determinantCovariantDerivative := by
  ext s x X
  simp only [SpinCConnectionForms4.determinantCovariantDerivative,
    coreChartCovariantDerivative]
  change _ + A.determinantOperatorForm (C.indexAt x) x X (s x) =
    _ + B.determinantOperatorForm (C.indexAt x) x X (s x)
  have hp : A.determinantOperatorForm (C.indexAt x) x = B.determinantOperatorForm (C.indexAt x) x := by
    simp only [SpinCConnectionForms4.determinantOperatorForm, hD _ _ (C.mem_baseSet_at x)]
  rw [hp]

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
/-- Active tangent and determinant coefficients identify the positive spin connection. -/
theorem positiveCovariantDerivative_eq_of_coefficients
    (A B : SpinCConnectionForms4 C)
    (hT : ∀ i, ∀ x ∈ C.baseSet i, A.tangentForm i x = B.tangentForm i x)
    (hD : ∀ i, ∀ x ∈ C.baseSet i, A.determinantForm i x = B.determinantForm i x) :
    A.positiveCovariantDerivative = B.positiveCovariantDerivative := by
  ext s x X
  simp only [SpinCConnectionForms4.positiveCovariantDerivative,
    coreChartCovariantDerivative]
  change _ + A.positiveForm (C.indexAt x) x X (s x) =
    _ + B.positiveForm (C.indexAt x) x X (s x)
  have hp : A.positiveForm (C.indexAt x) x = B.positiveForm (C.indexAt x) x := by
    simp only [SpinCConnectionForms4.positiveForm, SpinCConnectionForms4.matrixForm,
      hT _ _ (C.mem_baseSet_at x), hD _ _ (C.mem_baseSet_at x)]
  rw [hp]

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
/-- Active tangent and determinant coefficients identify the negative spin connection. -/
theorem negativeCovariantDerivative_eq_of_coefficients
    (A B : SpinCConnectionForms4 C)
    (hT : ∀ i, ∀ x ∈ C.baseSet i, A.tangentForm i x = B.tangentForm i x)
    (hD : ∀ i, ∀ x ∈ C.baseSet i, A.determinantForm i x = B.determinantForm i x) :
    A.negativeCovariantDerivative = B.negativeCovariantDerivative := by
  ext s x X
  simp only [SpinCConnectionForms4.negativeCovariantDerivative,
    coreChartCovariantDerivative]
  change _ + A.negativeForm (C.indexAt x) x X (s x) =
    _ + B.negativeForm (C.indexAt x) x X (s x)
  have hp : A.negativeForm (C.indexAt x) x = B.negativeForm (C.indexAt x) x := by
    simp only [SpinCConnectionForms4.negativeForm, SpinCConnectionForms4.matrixForm,
      hT _ _ (C.mem_baseSet_at x), hD _ _ (C.mem_baseSet_at x)]
  rw [hp]

/-- The original positive H1 Dirac extensions agree on the same fixed carrier. -/
theorem positiveH1Dirac_eq_of_coefficients
    (A B : SpinCConnectionForms4 C)
    (RA : SpinCFrameRegularity4 A g q) (RB : SpinCFrameRegularity4 B g q)
    (hT : ∀ i, ∀ x ∈ C.baseSet i, A.tangentForm i x = B.tangentForm i x)
    (hD : ∀ i, ∀ x ∈ C.baseSet i, A.determinantForm i x = B.determinantForm i x) :
    positiveH1Dirac C A g q hm RA ρ a b ha hb =
      positiveH1Dirac C B g q hm RB ρ a b ha hb := by
  have hSmooth (s : PositiveSmoothL2 C g) :
      positiveTestOperator A g q hm RA s = positiveTestOperator B g q hm RB s := by
    apply ContMDiffSection.ext
    intro x
    let u : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber := s
    change bundleDiracPlus A g q (⇑u) x = bundleDiracPlus B g q (⇑u) x
    simp only [bundleDiracPlus, positiveCovariantDerivative_eq_of_coefficients A B hT hD]
  apply positiveH1Dirac_unique C B g q hm RB ρ a b ha hb
  intro s
  rw [positiveH1Dirac_smooth, hSmooth]

/-- The original negative H1 Dirac extensions agree on the same fixed carrier. -/
theorem negativeH1Dirac_eq_of_coefficients
    (A B : SpinCConnectionForms4 C)
    (RA : SpinCFrameRegularity4 A g q) (RB : SpinCFrameRegularity4 B g q)
    (hT : ∀ i, ∀ x ∈ C.baseSet i, A.tangentForm i x = B.tangentForm i x)
    (hD : ∀ i, ∀ x ∈ C.baseSet i, A.determinantForm i x = B.determinantForm i x) :
    negativeH1Dirac C A g q hm RA ρ a b ha hb =
      negativeH1Dirac C B g q hm RB ρ a b ha hb := by
  have hSmooth (s : NegativeSmoothL2 C g) :
      negativeTestOperator A g q hm RA s = negativeTestOperator B g q hm RB s := by
    apply ContMDiffSection.ext
    intro x
    let u : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber := s
    change bundleDiracMinus A g q (⇑u) x = bundleDiracMinus B g q (⇑u) x
    simp only [bundleDiracMinus, negativeCovariantDerivative_eq_of_coefficients A B hT hD]
  apply negativeH1Dirac_unique C B g q hm RB ρ a b ha hb
  intro s
  rw [negativeH1Dirac_smooth, hSmooth]

#check @determinantCovariantDerivative_eq_of_coefficients
#print axioms determinantCovariantDerivative_eq_of_coefficients
#check @positiveCovariantDerivative_eq_of_coefficients
#print axioms positiveCovariantDerivative_eq_of_coefficients
#check @negativeCovariantDerivative_eq_of_coefficients
#print axioms negativeCovariantDerivative_eq_of_coefficients
#check @positiveH1Dirac_eq_of_coefficients
#print axioms positiveH1Dirac_eq_of_coefficients
#check @negativeH1Dirac_eq_of_coefficients
#print axioms negativeH1Dirac_eq_of_coefficients
end IndexTheory.SpinCIndex.ProConnectionEqualityConsumer
