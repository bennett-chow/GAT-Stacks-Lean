import IndexTheory.Index.SpinorWeakChartTranspose4

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

/-!
Finite coordinate coefficients of the actual directional first-order expression.
The algebra works for any finite direction family and includes dimension zero.
The coordinate-change identity uses an actual continuous linear equivalence,
with no isometry or differentiability assumption on the input function.
-/

noncomputable section

namespace IndexTheory.Index.ChartCoefficientAlgebra

open scoped BigOperators

variable {n : ℕ} {κ : Type*} [Fintype κ]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The actual principal coefficient in coordinate direction `j`. -/
def principalCoefficient (W : κ → EuclideanSpace ℝ (Fin n))
    (L : κ → F →L[ℝ] G) (j : Fin n) : F →L[ℝ] G :=
  ∑ r, (W r j) • L r

/-- The actual zeroth-order coefficient from the supplied connection matrices. -/
def zeroOrderCoefficient (L : κ → F →L[ℝ] G) (B : κ → F →L[ℝ] F) :
    F →L[ℝ] G :=
  ∑ r, (L r).comp (B r)

theorem sum_directional_eq_coefficients
    (W : κ → EuclideanSpace ℝ (Fin n)) (L : κ → F →L[ℝ] G)
    (B : κ → F →L[ℝ] F) (T : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (v : F) :
    (∑ r, L r (T (W r) + B r v)) =
      (∑ j, principalCoefficient W L j (T (EuclideanSpace.single j 1))) +
        zeroOrderCoefficient L B v := by
  have hT (r : κ) :
      T (W r) = ∑ j, (W r j) • T (EuclideanSpace.single j 1) := by
    have hw : W r = ∑ j, (W r j) • EuclideanSpace.single j 1 := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (W r)).symm
    calc
      T (W r) = T (∑ j, (W r j) • EuclideanSpace.single j 1) := congrArg T hw
      _ = _ := by simp only [map_sum, map_smul]
  simp only [map_add, Finset.sum_add_distrib, principalCoefficient,
    zeroOrderCoefficient, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply]
  congr 1
  simp_rw [hT, map_sum, map_smul]
  exact Finset.sum_comm

section Coordinates

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem fderiv_comp_equiv_symm_apply (e : E ≃L[ℝ] V) (ψ : V → F) (y : V) (w : E) :
    fderiv ℝ (ψ ∘ e) (e.symm y) w = fderiv ℝ ψ y (e w) := by
  rw [e.comp_right_fderiv]
  simp only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

end Coordinates

end IndexTheory.Index.ChartCoefficientAlgebra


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
    simpa only [ContinuousLinearEquiv.symm_apply_apply, chartInverse, Set.mem_preimage] using And.intro hz hb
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
    (a b : M) {f : M → F} (hf : ContMDiffOn I 𝓘(ℝ,F) ∞ f (C.baseSet (C.indexAt b)))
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
        (EuclideanSpace.single r 1))) (toEuclidean.symm y) := (hc.comp (toEuclidean.symm y) hi).contDiffAt
  exact toEuclidean.contDiff.contDiffAt.comp y
    (hc'.comp y toEuclidean.symm.contDiff.contDiffAt)


/-- Actual principal coefficients of the positive chiral operator, in the
fixed coordinate basis of the original chart L2 space. -/
def positivePrincipalCoefficient (a b : M) (j : Fin (Module.finrank ℝ E4)) (y : EuStd) :
    positiveSpinors →L[ℝ] negativeSpinors :=
  ChartCoefficientAlgebra.principalCoefficient (fun r => pushedFrameDirection (C := C) g q a b r y)
    (fun r => (chiralSymbolPlus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ) j

/-- Actual principal coefficients of the negative chiral operator. -/
def negativePrincipalCoefficient (a b : M) (j : Fin (Module.finrank ℝ E4)) (y : EuStd) :
    negativeSpinors →L[ℝ] positiveSpinors :=
  ChartCoefficientAlgebra.principalCoefficient (fun r => pushedFrameDirection (C := C) g q a b r y)
    (fun r => (chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ) j

/-- Actual positive zeroth-order coefficient, retaining the original Cartan
and determinant contributions through the existing positive connection form. -/
def positiveZerothCoefficient (a b : M) (y : EuStd) :
    positiveSpinors →L[ℝ] negativeSpinors :=
  ChartCoefficientAlgebra.zeroOrderCoefficient
    (fun r => (chiralSymbolPlus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ)
    (fun r => A.positiveForm (C.indexAt b) (chartInverse (I := I) a y)
      (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)))

/-- Actual negative zeroth-order coefficient. -/
def negativeZerothCoefficient (a b : M) (y : EuStd) :
    negativeSpinors →L[ℝ] positiveSpinors :=
  ChartCoefficientAlgebra.zeroOrderCoefficient
    (fun r => (chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ)
    (fun r => A.negativeForm (C.indexAt b) (chartInverse (I := I) a y)
      (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)))

set_option backward.isDefEq.respectTransparency false in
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

set_option backward.isDefEq.respectTransparency false in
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
set_option backward.isDefEq.respectTransparency false in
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
      rw [ChartCoefficientAlgebra.fderiv_comp_equiv_symm_apply]
      simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
      rw [pushedFrameDirection_eq_mfderiv g q a b r hy]
      rfl
    _ = _ := ChartCoefficientAlgebra.sum_directional_eq_coefficients
      (fun r => pushedFrameDirection (C := C) g q a b r y)
      (fun r => (chiralSymbolPlus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ)
      (fun r => A.positiveForm (C.indexAt b) (chartInverse (I := I) a y)
        (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1))) (fderiv ℝ ψ y) (ψ y)

omit [I.Boundaryless] in
set_option backward.isDefEq.respectTransparency false in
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
      rw [ChartCoefficientAlgebra.fderiv_comp_equiv_symm_apply]
      simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
      rw [pushedFrameDirection_eq_mfderiv g q a b r hy]
      rfl
    _ = _ := ChartCoefficientAlgebra.sum_directional_eq_coefficients
      (fun r => pushedFrameDirection (C := C) g q a b r y)
      (fun r => (chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ)
      (fun r => A.negativeForm (C.indexAt b) (chartInverse (I := I) a y)
        (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single r 1))) (fderiv ℝ ψ y) (ψ y)

end IndexTheory.Index.Spin4.ChartCoefficients4
