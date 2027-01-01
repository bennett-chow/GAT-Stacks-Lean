import IndexTheory.Index.SpinorWeakChartIntegrability4

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256

/-! Individual weighted chart summands against original completed L2 sections.
All support, smoothness, and integrability assertions are derived before splitting
the total weighted identity. No weak partial or Euclidean representative adapter
is assumed. This does not yet assert the Euclidean distribution equation. -/
noncomputable section
namespace IndexTheory.Index.Spin4.WeakChartSummands4
open Bundle Filter Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionLocalL2 WeakChartTranspose4 WeakChartIntegrability4
open scoped Manifold ContDiff Topology ENNReal

section Supported
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [IsManifold I ∞ M] in
theorem mvfderiv_eq_zero_of_notMem_tsupport {f : M → F} {x : M}
    (hx : x ∉ tsupport f) : mvfderiv I f x = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ => (0 : F) := notMem_tsupport_iff_eventuallyEq.mp hx
  unfold mvfderiv
  rw [he.mfderiv_eq]
  simp only [mfderiv_const, ContinuousLinearMap.comp_zero]

omit [IsManifold I ∞ M] in
theorem tsupport_derivative_test_subset (f : M → F) (X : ∀ x, TangentSpace I x)
    (L : F →L[ℝ] G) :
    tsupport (fun x => L (mvfderiv I f x (X x))) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hn
  apply hx
  change L (mvfderiv I f x (X x)) = 0
  rw [mvfderiv_eq_zero_of_notMem_tsupport hn]
  simp

theorem tsupport_coefficient_test_subset (f : M → F) (B : M → F →L[ℝ] F)
    (L : F →L[ℝ] G) :
    tsupport (fun x => L (B x (f x))) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hn
  apply hx
  change L (B x (f x)) = 0
  rw [image_eq_zero_of_notMem_tsupport hn]
  simp

theorem contMDiff_derivative_test
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ,F) ∞ f)
    (X : ∀ x, TangentSpace I x) (L : F →L[ℝ] G)
    {U : Set M} (hU : IsOpen U) (hs : tsupport f ⊆ U)
    (hX : ContMDiffOn I I.tangent ∞ (fun x => (⟨x,X x⟩ : TangentBundle I M)) U) :
    ContMDiff I 𝓘(ℝ,G) ∞ (fun x => L (mvfderiv I f x (X x))) := by
  apply contMDiff_of_tsupport
  intro x hx
  have hxu := hs (tsupport_derivative_test_subset f X L hx)
  have hd := contMDiffAt_mvfderiv_vector_apply hf.contMDiffAt
    (hX.contMDiffAt (hU.mem_nhds hxu))
  exact L.contDiff.contMDiff.contMDiffAt.comp x hd

omit [IsManifold I ∞ M] in
theorem contMDiff_coefficient_test
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ,F) ∞ f)
    (B : M → F →L[ℝ] F) (L : F →L[ℝ] G)
    {U : Set M} (hU : IsOpen U) (hs : tsupport f ⊆ U)
    (hB : ContMDiffOn I 𝓘(ℝ,F →L[ℝ] F) ∞ B U) :
    ContMDiff I 𝓘(ℝ,G) ∞ (fun x => L (B x (f x))) := by
  apply contMDiff_of_tsupport
  intro x hx
  have hxu := hs (tsupport_coefficient_test_subset f B L hx)
  exact L.contDiff.contMDiff.contMDiffAt.comp x
    ((hB.contMDiffAt (hU.mem_nhds hxu)).clm_apply hf.contMDiffAt)
end Supported

section Pairing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [SecondCountableTopology F] [CompleteSpace F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [UnitaryAtlas F V]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

/-- A genuine continuous supported test factor, not an assumed integrable
pairing, suffices for every original completed section. -/
theorem integrable_chartDensity_test_localL2
    (g : SmoothRiemannianMetric I M) (a b : M) {t : M → F}
    (ht : Continuous t) (hta : tsupport t ⊆ (chartAt H a).source)
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    IntegrableOn (fun y =>
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) *
        inner ℂ (t ((extChartAt I a).symm y))
          (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y)))
      (extChartAt I a).target (modelHaar (E := E)) := by
  let μ := riemannianVolumeMeasure I M g
  have htm : MemLp t 2 μ := ht.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace t)
  apply integrable_chartDensity_of_integrable_supported g a
    (f := fun x => inner ℂ (t x) (localL2 I μ b u x))
  · have h := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (htm.toLp t) (localL2 I μ b u)
    refine h.congr ?_
    filter_upwards [htm.coeFn_toLp] with x hx
    rw [hx]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hx (hta hs)), inner_zero_left]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Each genuine derivative test summand is separately integrable in the
actual weighted chart, from local smoothness of its direction field. -/
theorem integrable_chartDensity_derivative_localL2
    (g : SmoothRiemannianMetric I M) (a b : M) (ψ : E → G)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (X : ∀ x, TangentSpace I x) (L : G →L[ℝ] F)
    {U : Set M} (hU : IsOpen U)
    (hψU : (extChartAt I a).symm '' tsupport ψ ⊆ U)
    (hX : ContMDiffOn I I.tangent ∞ (fun x => (⟨x,X x⟩ : TangentBundle I M)) U)
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    IntegrableOn (fun y =>
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) *
        inner ℂ (L (fderiv ℝ ψ y
          (mfderiv I 𝓘(ℝ,E) (extChartAt I a) ((extChartAt I a).symm y)
            (X ((extChartAt I a).symm y)))))
          (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y)))
      (extChartAt I a).target (modelHaar (E := E)) := by
  let f := modelTestPullback (I := I) a ψ
  have hf := modelTestPullback_contMDiff a hψ hψc hψt
  have hfs : tsupport f ⊆ (extChartAt I a).symm '' tsupport ψ :=
    modelTestPullback_tsupport a hψc hψt
  have hfa : tsupport f ⊆ (chartAt H a).source := by
    rintro x hx
    obtain ⟨z,hz,rfl⟩ := hfs hx
    simpa only [extChartAt_source] using (extChartAt I a).map_target (hψt hz)
  have ht := contMDiff_derivative_test hf X L hU (hfs.trans hψU) hX
  have hi := integrable_chartDensity_test_localL2 g a b ht.continuous
    ((tsupport_derivative_test_subset f X L).trans hfa) u
  apply hi.congr_fun (hs := measurableSet_extChartAt_target a)
  intro y hy
  dsimp only [f]
  rw [mvfderiv_modelTestPullback a hψ ((extChartAt I a).map_target hy),
    (extChartAt I a).right_inv hy]

/-- Each genuine zeroth-order coefficient test summand is separately
integrable without assuming integrability of the desired pairing. -/
theorem integrable_chartDensity_coefficient_localL2
    (g : SmoothRiemannianMetric I M) (a b : M) (ψ : E → G)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (B : M → G →L[ℝ] G) (L : G →L[ℝ] F)
    {U : Set M} (hU : IsOpen U)
    (hψU : (extChartAt I a).symm '' tsupport ψ ⊆ U)
    (hB : ContMDiffOn I 𝓘(ℝ,G →L[ℝ] G) ∞ B U)
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    IntegrableOn (fun y =>
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) *
        inner ℂ (L (B ((extChartAt I a).symm y) (ψ y)))
          (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y)))
      (extChartAt I a).target (modelHaar (E := E)) := by
  let f := modelTestPullback (I := I) a ψ
  have hf := modelTestPullback_contMDiff a hψ hψc hψt
  have hfs : tsupport f ⊆ (extChartAt I a).symm '' tsupport ψ :=
    modelTestPullback_tsupport a hψc hψt
  have hfa : tsupport f ⊆ (chartAt H a).source := by
    rintro x hx
    obtain ⟨z,hz,rfl⟩ := hfs hx
    simpa only [extChartAt_source] using (extChartAt I a).map_target (hψt hz)
  have ht := contMDiff_coefficient_test hf B L hU (hfs.trans hψU) hB
  have hi := integrable_chartDensity_test_localL2 g a b ht.continuous
    ((tsupport_coefficient_test_subset f B L).trans hfa) u
  apply hi.congr_fun (hs := measurableSet_extChartAt_target a)
  intro y hy
  dsimp only [f]
  rw [modelTestPullback_inverseChart a hy]
end Pairing

section Chiral
open WeakDirac4
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual negative chiral derivative summand, before adding connection terms. -/
def negativeDerivativeSummand (a b : M) (ψ : E4 → negativeSpinors) (r : Fin 4) (y : E4) : positiveSpinors :=
  chiralSymbolMinus (EuclideanSpace.single r 1)
    (fderiv ℝ ψ y
      (mfderiv I 𝓘(ℝ,E4) (extChartAt I a) ((extChartAt I a).symm y)
        (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1))))

/-- The actual negative chiral connection summand, with its inherited coefficient normalization. -/
def negativeCoefficientSummand (a b : M) (ψ : E4 → negativeSpinors) (r : Fin 4) (y : E4) : positiveSpinors :=
  chiralSymbolMinus (EuclideanSpace.single r 1)
    (A.negativeForm (C.indexAt b) ((extChartAt I a).symm y)
      (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)) (ψ y))

include R in
set_option backward.isDefEq.respectTransparency false in
/-- Each derivative and connection summand in the actual negative test expression
is separately integrable against every original completed opposite-chirality input. -/
theorem integrable_negative_chart_summands (a b : M) (ψ : E4 → negativeSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    (u : PositiveL2Space C g) (r : Fin 4) :
    IntegrableOn (fun y =>
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ
        (negativeDerivativeSummand (C := C) g q a b ψ r y)
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y)))
      (extChartAt I a).target (modelHaar (E := E4)) ∧
    IntegrableOn (fun y =>
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ
        (negativeCoefficientSummand A g q a b ψ r y)
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y)))
      (extChartAt I a).target (modelHaar (E := E4)) := by
  constructor
  · exact integrable_chartDensity_derivative_localL2 g a b ψ hψ hψc hψt
      (fun x => ((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))
      ((chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ)
      (C.isOpen_baseSet (C.indexAt b)) hψb (R.frame_smooth (C.indexAt b) r) u
  · exact integrable_chartDensity_coefficient_localL2 g a b ψ hψ hψc hψt
      (fun x => A.negativeForm (C.indexAt b) x
        (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)))
      ((chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ)
      (C.isOpen_baseSet (C.indexAt b)) hψb (R.negativeForm_smooth (C.indexAt b) r) u

/-- The actual positive chiral derivative summand, before adding connection terms. -/
def positiveDerivativeSummand (a b : M) (ψ : E4 → positiveSpinors) (r : Fin 4) (y : E4) : negativeSpinors :=
  chiralSymbolPlus (EuclideanSpace.single r 1)
    (fderiv ℝ ψ y
      (mfderiv I 𝓘(ℝ,E4) (extChartAt I a) ((extChartAt I a).symm y)
        (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1))))

/-- The actual positive chiral connection summand, with its inherited coefficient normalization. -/
def positiveCoefficientSummand (a b : M) (ψ : E4 → positiveSpinors) (r : Fin 4) (y : E4) : negativeSpinors :=
  chiralSymbolPlus (EuclideanSpace.single r 1)
    (A.positiveForm (C.indexAt b) ((extChartAt I a).symm y)
      (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)) (ψ y))

include R in
set_option backward.isDefEq.respectTransparency false in
/-- Each derivative and connection summand in the actual positive test expression
is separately integrable against every original completed opposite-chirality input. -/
theorem integrable_positive_chart_summands (a b : M) (ψ : E4 → positiveSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    (u : NegativeL2Space C g) (r : Fin 4) :
    IntegrableOn (fun y =>
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ
        (positiveDerivativeSummand (C := C) g q a b ψ r y)
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y)))
      (extChartAt I a).target (modelHaar (E := E4)) ∧
    IntegrableOn (fun y =>
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ
        (positiveCoefficientSummand A g q a b ψ r y)
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y)))
      (extChartAt I a).target (modelHaar (E := E4)) := by
  constructor
  · exact integrable_chartDensity_derivative_localL2 g a b ψ hψ hψc hψt
      (fun x => ((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))
      ((chiralSymbolPlus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ)
      (C.isOpen_baseSet (C.indexAt b)) hψb (R.frame_smooth (C.indexAt b) r) u
  · exact integrable_chartDensity_coefficient_localL2 g a b ψ hψ hψc hψt
      (fun x => A.positiveForm (C.indexAt b) x
        (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)))
      ((chiralSymbolPlus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ)
      (C.isOpen_baseSet (C.indexAt b)) hψb (R.positiveForm_smooth (C.indexAt b) r) u

omit [T2Space M] [CompactSpace M] in
/-- Pointwise splitting retains the original Dirac expression and its coefficients. -/
theorem negativeChartExpression_eq_sum (a b : M) (ψ : E4 → negativeSpinors) (y : E4) :
    negativeChartExpression A g q a b ψ y = ∑ r : Fin 4,
      (negativeDerivativeSummand (C := C) g q a b ψ r y +
        negativeCoefficientSummand A g q a b ψ r y) := by
  unfold negativeChartExpression negativeDerivativeSummand negativeCoefficientSummand
  simp only [map_add]

include R in
set_option backward.isDefEq.respectTransparency false in
/-- The weighted integral of the actual test operator can now be split into
its eight separate summand integrals, with all integrability proved internally. -/
theorem integral_negative_chartExpression_eq_sum (a b : M) (ψ : E4 → negativeSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    (u : PositiveL2Space C g) :
    (∫ y in (extChartAt I a).target,
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ
        (negativeChartExpression A g q a b ψ y)
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y))
      ∂modelHaar (E := E4)) =
    ∑ r : Fin 4,
      ((∫ y in (extChartAt I a).target,
        (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ
          (negativeDerivativeSummand (C := C) g q a b ψ r y)
          (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y))
        ∂modelHaar (E := E4)) +
      (∫ y in (extChartAt I a).target,
        (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ
          (negativeCoefficientSummand A g q a b ψ r y)
          (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y))
        ∂modelHaar (E := E4))) := by
  have hi := integrable_negative_chart_summands A g q R a b ψ hψ hψc hψt hψb u
  simp_rw [negativeChartExpression_eq_sum, sum_inner, inner_add_left, Finset.mul_sum, mul_add]
  have he := integral_finsetSum (Finset.univ : Finset (Fin 4)) (fun r _ => (hi r).1.add (hi r).2)
  simp only [Pi.add_apply] at he
  refine he.trans ?_
  apply Finset.sum_congr rfl
  intro r _
  exact integral_add (hi r).1 (hi r).2

omit [T2Space M] [CompactSpace M] in
/-- Pointwise splitting retains the original Dirac expression and its coefficients. -/
theorem positiveChartExpression_eq_sum (a b : M) (ψ : E4 → positiveSpinors) (y : E4) :
    positiveChartExpression A g q a b ψ y = ∑ r : Fin 4,
      (positiveDerivativeSummand (C := C) g q a b ψ r y +
        positiveCoefficientSummand A g q a b ψ r y) := by
  unfold positiveChartExpression positiveDerivativeSummand positiveCoefficientSummand
  simp only [map_add]

include R in
set_option backward.isDefEq.respectTransparency false in
/-- The weighted integral of the actual test operator can now be split into
its eight separate summand integrals, with all integrability proved internally. -/
theorem integral_positive_chartExpression_eq_sum (a b : M) (ψ : E4 → positiveSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    (u : NegativeL2Space C g) :
    (∫ y in (extChartAt I a).target,
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ
        (positiveChartExpression A g q a b ψ y)
        (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y))
      ∂modelHaar (E := E4)) =
    ∑ r : Fin 4,
      ((∫ y in (extChartAt I a).target,
        (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ
          (positiveDerivativeSummand (C := C) g q a b ψ r y)
          (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y))
        ∂modelHaar (E := E4)) +
      (∫ y in (extChartAt I a).target,
        (chartDensity g a ((extChartAt I a).symm y) : ℂ) * inner ℂ
          (positiveCoefficientSummand A g q a b ψ r y)
          (localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y))
        ∂modelHaar (E := E4))) := by
  have hi := integrable_positive_chart_summands A g q R a b ψ hψ hψc hψt hψb u
  simp_rw [positiveChartExpression_eq_sum, sum_inner, inner_add_left, Finset.mul_sum, mul_add]
  have he := integral_finsetSum (Finset.univ : Finset (Fin 4)) (fun r _ => (hi r).1.add (hi r).2)
  simp only [Pi.add_apply] at he
  refine he.trans ?_
  apply Finset.sum_congr rfl
  intro r _
  exact integral_add (hi r).1 (hi r).2

end Chiral
end IndexTheory.Index.Spin4.WeakChartSummands4
