import Continuation.SpinCCompatibility.Donor.NativeSmoothRegularity
import Continuation.DiracFirstJet.Donor.ChartExpression
import Continuation.DiracFirstJet.Donor.ChartCoefficientAlgebra

/-! Selected original chart coefficient definitions and identities. -/
noncomputable section
namespace IndexTheory.Index.Spin4.ChartCoefficients4
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)

/-- The actual common base-chart and bundle-chart domain in the existing
Euclidean coordinate space. The two centers remain independent. -/
def chartCoefficientDomain (a b : M) : Set EuStd :=
  toEuclidean '' ((extChartAt I a).target ∩
    (extChartAt I a).symm ⁻¹' C.baseSet (C.indexAt b))

/-- The genuine inverse base chart after the fixed coordinate equivalence. -/
def chartInverse (a : M) (y : EuStd) : M :=
  (extChartAt I a).symm (toEuclidean.symm y)

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem mem_chartCoefficientDomain (a b : M) (y : EuStd) :
    y ∈ chartCoefficientDomain (C := C) a b ↔
      toEuclidean.symm y ∈ (extChartAt I a).target ∧
        chartInverse (I := I) a y ∈ C.baseSet (C.indexAt b) := by
  constructor
  · rintro ⟨z, ⟨hz,hb⟩, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply, chartInverse, Set.mem_preimage]
      using And.intro hz hb
  · rintro ⟨hz,hb⟩
    exact ⟨toEuclidean.symm y, ⟨hz,hb⟩, toEuclidean.apply_symm_apply y⟩

omit [IsManifold I ∞ M] in
theorem isOpen_chartCoefficientDomain (a b : M) :
    IsOpen (chartCoefficientDomain (C := C) a b) := by
  apply toEuclidean.isOpenMap
  exact (continuousOn_extChartAt_symm a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) (C.isOpen_baseSet (C.indexAt b))

/-- The selected local metric frame transported into actual EuStd coordinates. -/
def pushedFrameDirection (a b : M) (r : Fin 4) (y : EuStd) : EuStd :=
  toEuclidean (frameChartDirection a
    (fun x => ((q (C.indexAt b) x).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single r 1)) (toEuclidean.symm y))

omit [I.Boundaryless] in
/-- This coordinate field is exactly the manifold derivative of the chart
applied to the given tangent frame; no new frame is introduced. -/
theorem pushedFrameDirection_eq_mfderiv (a b : M) (r : Fin 4) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    pushedFrameDirection (C := C) g q a b r y =
      toEuclidean (mfderiv I 𝓘(ℝ,E4) (extChartAt I a) (chartInverse (I := I) a y)
        (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1))) := by
  have hz := ((mem_chartCoefficientDomain (C := C) a b y).mp hy).1
  have hs : chartInverse (I := I) a y ∈ (chartAt H a).source := by
    simpa only [chartInverse, extChartAt_source] using (extChartAt I a).map_target hz
  change (extChartAt I a).symm (toEuclidean.symm y) ∈ (chartAt H a).source at hs
  simp only [pushedFrameDirection, frameChartDirection, chartESectionRepr, chartInverse]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hs]
  rfl

/-- Local smoothness of a pulled actual coefficient function. -/
theorem contDiffAt_chartInverse_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : M) {f : M → F} (hf : ContMDiffOn I 𝓘(ℝ, F) ∞ f (C.baseSet (C.indexAt b)))
    {y : EuStd} (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    ContDiffAt ℝ ∞ (fun z => f (chartInverse (I := I) a z)) y := by
  obtain ⟨hz,hb⟩ := (mem_chartCoefficientDomain (C := C) a b y).mp hy
  have hi := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  have hf' := hf.contMDiffAt ((C.isOpen_baseSet (C.indexAt b)).mem_nhds hb)
  have hf'' : ContDiffAt ℝ ∞ (f ∘ (extChartAt I a).symm) (toEuclidean.symm y) :=
    (hf'.comp (toEuclidean.symm y) hi).contDiffAt
  exact hf''.comp y toEuclidean.symm.contDiff.contDiffAt

/-- Actual frame regularity produces smooth Euclidean direction coefficients
on the precise intersection domain, with no global frame assumption. -/
theorem contDiffAt_pushedFrameDirection (R : SpinCFrameRegularity4 A g q)
    (a b : M) (r : Fin 4) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    ContDiffAt ℝ ∞ (pushedFrameDirection (C := C) g q a b r) y := by
  obtain ⟨hz,hb⟩ := (mem_chartCoefficientDomain (C := C) a b y).mp hy
  have hs : chartInverse (I := I) a y ∈ (chartAt H a).source := by
    simpa only [chartInverse, extChartAt_source] using (extChartAt I a).map_target hz
  have hbase : chartInverse (I := I) a y ∈ (trivializationAt E4 (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hs
  have hframe := (R.frame_smooth (C.indexAt b) r).contMDiffAt
    ((C.isOpen_baseSet (C.indexAt b)).mem_nhds hb)
  have hc := (contMDiffAt_section_iff_chartE I a _ hbase).mp hframe
  have hi := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  have hc' : ContDiffAt ℝ ∞
      (frameChartDirection a (fun x => ((q (C.indexAt b) x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1))) (toEuclidean.symm y) :=
      (hc.comp (toEuclidean.symm y) hi).contDiffAt
  exact toEuclidean.contDiff.contDiffAt.comp y
    (hc'.comp y toEuclidean.symm.contDiff.contDiffAt)


/-- Actual principal coefficients of the positive chiral operator, in the
fixed coordinate basis of the original chart L2 space. -/
def positivePrincipalCoefficient (a b : M) (j : Fin (Module.finrank ℝ E4)) (y : EuStd) :
    positiveSpinors →L[ℝ] negativeSpinors :=
  ChartCoefficientAlgebra.principalCoefficient (fun r => pushedFrameDirection (C := C) g q a b r y)
    (fun r =>
      (chiralSymbolPlus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ) j

/-- Actual principal coefficients of the negative chiral operator. -/
def negativePrincipalCoefficient (a b : M) (j : Fin (Module.finrank ℝ E4)) (y : EuStd) :
    negativeSpinors →L[ℝ] positiveSpinors :=
  ChartCoefficientAlgebra.principalCoefficient (fun r => pushedFrameDirection (C := C) g q a b r y)
    (fun r =>
      (chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ) j

/-- Actual positive zeroth-order coefficient, retaining the original Cartan
and determinant contributions through the existing positive connection form. -/
def positiveZerothCoefficient (a b : M) (y : EuStd) :
    positiveSpinors →L[ℝ] negativeSpinors :=
  ChartCoefficientAlgebra.zeroOrderCoefficient
    (fun r =>
      (chiralSymbolPlus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ)
    (fun r => A.positiveForm (C.indexAt b) (chartInverse (I := I) a y)
      (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)))

/-- Actual negative zeroth-order coefficient. -/
def negativeZerothCoefficient (a b : M) (y : EuStd) :
    negativeSpinors →L[ℝ] positiveSpinors :=
  ChartCoefficientAlgebra.zeroOrderCoefficient
    (fun r =>
      (chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ)
    (fun r => A.negativeForm (C.indexAt b) (chartInverse (I := I) a y)
      (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)))

theorem contDiffOn_positivePrincipalCoefficient (R : SpinCFrameRegularity4 A g q)
    (a b : M) (j : Fin (Module.finrank ℝ E4)) :
    ContDiffOn ℝ ∞ (positivePrincipalCoefficient (C := C) g q a b j)
      (chartCoefficientDomain (C := C) a b) := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  unfold positivePrincipalCoefficient ChartCoefficientAlgebra.principalCoefficient
  apply ContDiffAt.sum
  intro r _
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp y
    (contDiffAt_pushedFrameDirection A g q R a b r hy)).smul contDiffAt_const

theorem contDiffOn_negativePrincipalCoefficient (R : SpinCFrameRegularity4 A g q)
    (a b : M) (j : Fin (Module.finrank ℝ E4)) :
    ContDiffOn ℝ ∞ (negativePrincipalCoefficient (C := C) g q a b j)
      (chartCoefficientDomain (C := C) a b) := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  unfold negativePrincipalCoefficient ChartCoefficientAlgebra.principalCoefficient
  apply ContDiffAt.sum
  intro r _
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp y
    (contDiffAt_pushedFrameDirection A g q R a b r hy)).smul contDiffAt_const

theorem contDiffOn_positiveZerothCoefficient (R : SpinCFrameRegularity4 A g q)
    (a b : M) :
    ContDiffOn ℝ ∞ (positiveZerothCoefficient A g q a b)
      (chartCoefficientDomain (C := C) a b) := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  unfold positiveZerothCoefficient ChartCoefficientAlgebra.zeroOrderCoefficient
  apply ContDiffAt.sum
  intro r _
  exact contDiffAt_const.clm_comp
    (contDiffAt_chartInverse_comp (C := C) a b (R.positiveForm_smooth (C.indexAt b) r) hy)

theorem contDiffOn_negativeZerothCoefficient (R : SpinCFrameRegularity4 A g q)
    (a b : M) :
    ContDiffOn ℝ ∞ (negativeZerothCoefficient A g q a b)
      (chartCoefficientDomain (C := C) a b) := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  unfold negativeZerothCoefficient ChartCoefficientAlgebra.zeroOrderCoefficient
  apply ContDiffAt.sum
  intro r _
  exact contDiffAt_const.clm_comp
    (contDiffAt_chartInverse_comp (C := C) a b (R.negativeForm_smooth (C.indexAt b) r) hy)


omit [I.Boundaryless] in
/-- Exact coordinate expansion of the existing positive chiral expression.
No weak derivatives, smoothness of the test function, or formal-adjoint law
is assumed; invertible linear precomposition preserves the total fderivative. -/
theorem positiveChartExpression_eq_coefficients (a b : M) (ψ : EuStd → positiveSpinors)
    {y : EuStd} (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    WeakChartTranspose4.positiveChartExpression A g q a b (ψ ∘ toEuclidean) (toEuclidean.symm y) =
      (∑ j, positivePrincipalCoefficient (C := C) g q a b j y
        (fderiv ℝ ψ y (EuclideanSpace.single j 1))) +
          positiveZerothCoefficient A g q a b y (ψ y) := by
  calc
    _ = ∑ r : Fin 4, chiralSymbolPlus (EuclideanSpace.single r 1)
        (fderiv ℝ ψ y (pushedFrameDirection (C := C) g q a b r y) +
          A.positiveForm (C.indexAt b) (chartInverse (I := I) a y)
            (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
              (EuclideanSpace.single r 1)) (ψ y)) := by
      unfold WeakChartTranspose4.positiveChartExpression
      apply Finset.sum_congr rfl
      intro r _
      let w : E4 := mfderiv I 𝓘(ℝ, E4) (extChartAt I a) (chartInverse (I := I) a y)
        (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1))
      have hd := ChartCoefficientAlgebra.fderiv_comp_equiv_symm_apply
        (toEuclidean : E4 ≃L[ℝ] EuStd) ψ y w
      have hp := pushedFrameDirection_eq_mfderiv (C := C) g q a b r hy
      apply congrArg (chiralSymbolPlus (EuclideanSpace.single r 1))
      apply congrArg₂ (fun u v : positiveSpinors => u + v)
      · exact hd.trans (congrArg (fderiv ℝ ψ y) hp.symm)
      · simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
        rfl
    _ = _ := ChartCoefficientAlgebra.sum_directional_eq_coefficients
      (fun r => pushedFrameDirection (C := C) g q a b r y)
      (fun r =>
      (chiralSymbolPlus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ)
      (fun r => A.positiveForm (C.indexAt b) (chartInverse (I := I) a y)
        (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1))) (fderiv ℝ ψ y) (ψ y)

omit [I.Boundaryless] in
/-- Exact coordinate expansion of the existing negative chiral expression.
No weak derivatives, smoothness of the test function, or formal-adjoint law
is assumed; invertible linear precomposition preserves the total fderivative. -/
theorem negativeChartExpression_eq_coefficients (a b : M) (ψ : EuStd → negativeSpinors)
    {y : EuStd} (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    WeakChartTranspose4.negativeChartExpression A g q a b (ψ ∘ toEuclidean) (toEuclidean.symm y) =
      (∑ j, negativePrincipalCoefficient (C := C) g q a b j y
        (fderiv ℝ ψ y (EuclideanSpace.single j 1))) +
          negativeZerothCoefficient A g q a b y (ψ y) := by
  calc
    _ = ∑ r : Fin 4, chiralSymbolMinus (EuclideanSpace.single r 1)
        (fderiv ℝ ψ y (pushedFrameDirection (C := C) g q a b r y) +
          A.negativeForm (C.indexAt b) (chartInverse (I := I) a y)
            (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
              (EuclideanSpace.single r 1)) (ψ y)) := by
      unfold WeakChartTranspose4.negativeChartExpression
      apply Finset.sum_congr rfl
      intro r _
      let w : E4 := mfderiv I 𝓘(ℝ, E4) (extChartAt I a) (chartInverse (I := I) a y)
        (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1))
      have hd := ChartCoefficientAlgebra.fderiv_comp_equiv_symm_apply
        (toEuclidean : E4 ≃L[ℝ] EuStd) ψ y w
      have hp := pushedFrameDirection_eq_mfderiv (C := C) g q a b r hy
      apply congrArg (chiralSymbolMinus (EuclideanSpace.single r 1))
      apply congrArg₂ (fun u v : negativeSpinors => u + v)
      · exact hd.trans (congrArg (fderiv ℝ ψ y) hp.symm)
      · simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
        rfl
    _ = _ := ChartCoefficientAlgebra.sum_directional_eq_coefficients
      (fun r => pushedFrameDirection (C := C) g q a b r y)
      (fun r =>
      (chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ)
      (fun r => A.negativeForm (C.indexAt b) (chartInverse (I := I) a y)
        (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1))) (fderiv ℝ ψ y) (ψ y)

end IndexTheory.Index.Spin4.ChartCoefficients4
