import IndexTheory.Index.SpinCBundleWeitzenbock4
import IndexTheory.Index.SpinCBundleVariation4

/-!
# Actual Dirac squares under a smooth determinant perturbation

A genuine smooth real cotangent section b changes the constructed reference
connection on the same determinant line by i b. Its true local curvature is
F_ref + i d b. Both original chiral Dirac squares equal their actual perturbed
negative metric Hessian trace plus scalar curvature/4 and Clifford curvature/2.
All coefficient and section regularity is derived from the geometric input.

The results are expressed in every compatible fixed chart and at every point.
Intrinsic tensor descent of the curvature action, rough parameters, formal
adjoints and analytic estimates are separate obligations.
-/

namespace IndexTheory.Index.Spin4.VariationWeitzenbock4
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open BundleSquareTransport4 BundleConnectionLaplacian4 DeterminantCurvature4
open TwoFormRepresentation4
open scoped Manifold ContDiff Topology Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1500000

section ActualDeterminant
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

private instance determinantTopologicalAdd :
    ∀ x, IsTopologicalAddGroup (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)
private instance determinantSMul :
    ∀ x, ContinuousSMul ℝ (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)
private instance determinantMemAtlas (i : ι) :
    MemTrivializationAtlas (C.determinantRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
private instance determinantComplexMemAtlas (i : ι) :
    MemTrivializationAtlas (C.determinantCore.localTriv i) := ⟨⟨i, rfl⟩⟩

omit [IsManifold I ∞ M] in
/-- The actual determinant connection has the given affine coefficient in
its original line chart, derived from the genuine core connection. -/
theorem determinantCovariantDerivative_connectionForm (A : SpinCConnectionForms4 C)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) (X : TangentSpace I x) (v : ℂ) :
    A.determinantCovariantDerivative.connectionForm (C.determinantCore.localTriv i) x X v =
      A.determinantForm i x X * v :=
  coreChartCovariantDerivative_connectionForm C.determinantRealCore A.determinantOperatorForm
    A.determinantOperatorForm_overlap i hx X v

variable [FiniteDimensional ℝ E]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The inverse-chart connection coefficient is the actual pullback of the
same determinant one-form, acting by scalar multiplication. -/
theorem determinantCovariantDerivative_chartConnectionForm (A : SpinCConnectionForms4 C)
    (i : ι) (a : M) {z : E} (hx : (extChartAt I a).symm z ∈ C.baseSet i) :
    chartConnectionForm A.determinantCovariantDerivative (C.determinantCore.localTriv i)
        (extChartAt I a).symm z =
      scalarOperatorForm (inverseChartPullback (A.determinantForm i) a) z := by
  ext X v
  change A.determinantCovariantDerivative.connectionForm (C.determinantCore.localTriv i)
    ((extChartAt I a).symm z) _ v = _
  rw [determinantCovariantDerivative_connectionForm A i hx]
  rfl

end ActualDeterminant

section Scalar
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Multiplication by the imaginary unit, as a fixed real continuous linear map. -/
def imaginaryInclusion : ℝ →L[ℝ] ℂ := (Complex.I : ℂ) • Complex.ofRealCLM

@[simp] theorem imaginaryInclusion_apply (t : ℝ) :
    imaginaryInclusion t = Complex.I * (t : ℂ) := rfl

/-- The actual exterior derivative of a real coordinate one-form. -/
def realExteriorDerivative (β : V → V →L[ℝ] ℝ) (x : V) (X Y : V) : ℝ :=
  fderiv ℝ β x X Y - fderiv ℝ β x Y X

/-- Adding the imaginary real form changes the genuine scalar curvature
by exactly `i dβ`; the determinant coefficient is not halved here. -/
theorem exteriorDerivative_add_imaginary
    {α : V → V →L[ℝ] ℂ} {β : V → V →L[ℝ] ℝ} {x : V}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) (X Y : V) :
    fderiv ℝ (fun y => α y + imaginaryInclusion.comp (β y)) x X Y -
        fderiv ℝ (fun y => α y + imaginaryInclusion.comp (β y)) x Y X =
      (fderiv ℝ α x X Y - fderiv ℝ α x Y X) +
        Complex.I * (realExteriorDerivative β x X Y : ℂ) := by
  have hb := (hasFDerivAt_const (imaginaryInclusion : ℝ →L[ℝ] ℂ) x).clm_comp hβ.hasFDerivAt
  have hd := (hα.hasFDerivAt.add hb).fderiv
  change fderiv ℝ (fun y => α y + imaginaryInclusion.comp (β y)) x = _ at hd
  rw [hd]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    map_zero, zero_apply, add_zero, imaginaryInclusion_apply,
    realExteriorDerivative, Complex.ofReal_sub]
  ring

end Scalar

section SmoothPerturbation
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A genuine smooth real cotangent section on the original tangent bundle. -/
abbrev SmoothRealOneForm := ContMDiffSection I (E4 →L[ℝ] ℝ) ∞
  (fun x : M => TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x)

theorem contMDiffAt_realOneForm_apply (b : SmoothRealOneForm (I := I) (M := M))
    {X : ∀ x : M, TangentSpace I x} {x : M}
    (hX : ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => b y (X y)) x := by
  have h := b.contMDiff.contMDiffAt.clm_bundle_apply hX
  rw [contMDiffAt_section] at h
  exact h

theorem contMDiffAt_imaginaryOneForm_apply (b : SmoothRealOneForm (I := I) (M := M))
    {X : ∀ x : M, TangentSpace I x} {x : M}
    (hX : ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => imaginaryOneForm b y (X y)) x :=
  (imaginaryInclusion.contDiff (n := ∞)).contMDiff.contMDiffAt.comp x
    (contMDiffAt_realOneForm_apply b hX)


variable [I.Boundaryless]

/-- Operator-valued smoothness of the actual cotangent pullback, using the
smooth Hom section and the smooth tangent map of the local inverse chart. -/
theorem contDiffAt_inverseChartPullback_realOneForm
    (b : SmoothRealOneForm (I := I) (M := M)) (a : M) {z : E4}
    (hz : z ∈ (extChartAt I a).target) :
    ContDiffAt ℝ ∞ (inverseChartPullback b a) z := by
  have hf := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  apply ContMDiffAt.contDiffAt
  apply contMDiffAt_clm_of_pointwise
  intro X
  have hs : ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
      (fun y : E4 => (⟨y, (tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, E4)) y).symm X⟩ : TangentBundle 𝓘(ℝ, E4) E4)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hX := (hf.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
    hs.contMDiffAt hf
  have h := (b.contMDiff.contMDiffAt.comp z hf).clm_bundle_apply hX
  exact (contMDiffAt_totalSpace.mp h).2


variable {ι : Type*} {C : SpinCCocycle4 I M ι}

omit [I.Boundaryless] in
/-- Pullback of the actual perturbed determinant form, with its full line
weight and the same genuine real cotangent section. -/
theorem inverseChartPullback_addImaginary (A : SpinCConnectionForms4 C)
    (b : SmoothRealOneForm (I := I) (M := M)) (i : ι) (a : M) :
    inverseChartPullback
        ((A.addDeterminant (imaginaryOneForm b) (imaginaryOneForm_imaginary b)).determinantForm i) a =
      fun z => inverseChartPullback (A.determinantForm i) a z +
        imaginaryInclusion.comp (inverseChartPullback b a z) := by
  funext z
  ext X
  rfl

variable [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The same original spin-c connection, perturbed on its determinant line
by the imaginary multiple of a genuine smooth real cotangent section. -/
def perturbedGeometricForms (b : SmoothRealOneForm (I := I) (M := M)) : SpinCConnectionForms4 C :=
  (BundleDiracComposition4.geometricForms g q hmatch hq).addDeterminant
    (imaginaryOneForm b) (imaginaryOneForm_imaginary b)

omit [I.Boundaryless] in
/-- All frame regularity follows from the actual reference geometry and
smoothness of the real cotangent section; it is not a new input field. -/
theorem perturbedGeometricForms_regularity (b : SmoothRealOneForm (I := I) (M := M)) :
    SpinCFrameRegularity4 (perturbedGeometricForms g q hmatch hq b) g q := by
  apply (BundleDiracComposition4.geometricForms_regularity g q hmatch hq).addDeterminant
  intro i j x hx
  exact (contMDiffAt_imaginaryOneForm_apply b
    ((hq i (EuclideanSpace.single j 1)).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx))).contMDiffWithinAt

end SmoothPerturbation

section PerturbedCurvature
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

/-- The explicit pullback of the actual perturbed determinant coefficient. -/
def perturbedDeterminantChartForm (C : SpinCCocycle4 I M ι)
    (b : SmoothRealOneForm (I := I) (M := M)) (i : ι) (a : M) (z : E4) : E4 →L[ℝ] ℂ :=
  inverseChartPullback (DeterminantConnection4.determinantForm C i) a z +
    imaginaryInclusion.comp (inverseChartPullback b a z)

theorem contDiffAt_perturbedDeterminantChartForm
    (b : SmoothRealOneForm (I := I) (M := M)) (i : ι) (a : M) {z : E4}
    (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    ContDiffAt ℝ ∞ (perturbedDeterminantChartForm C b i a) z :=
  (BundleWeitzenbock4.Helpers.contDiffAt_inverseChartPullback_determinantForm C i a hz).add
    (contDiffAt_const.clm_comp (contDiffAt_inverseChartPullback_realOneForm b a hz.1))

/-- The real perturbation curvature is the actual exterior derivative of its
pullback, with one coordinate for each increasing tangent-frame pair. -/
def perturbationExteriorDerivativeInFrame (g : SmoothRiemannianMetric I M)
    (r : ∀ x : M, MetricTangentCoframe g x) (b : SmoothRealOneForm (I := I) (M := M))
    (a : M) (z : E4) (p : Fin 6) : ℝ :=
  realExteriorDerivative (inverseChartPullback b a) z
    (chartMetricDirections4 g r a z (pairFirst p))
    (chartMetricDirections4 g r a z (pairSecond p))

/-- The moving-frame curvature coefficient is the actual reference curvature
plus `i db`, with neither a supplied curvature field nor an extra factor of two. -/
theorem determinantCurvatureCoordinates_perturbed
    (g : SmoothRiemannianMetric I M) (r : ∀ x : M, MetricTangentCoframe g x)
    (b : SmoothRealOneForm (I := I) (M := M)) (i : ι) (a : M) {z : E4}
    (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    determinantCurvatureCoordinates (perturbedDeterminantChartForm C b i a)
        (chartMetricDirections4 g r a) z =
      fun p => BundleWeitzenbock4.determinantCurvatureInFrame (C := C) g r i a z p +
        Complex.I * (perturbationExteriorDerivativeInFrame g r b a z p : ℂ) := by
  funext p
  have hα := (BundleWeitzenbock4.Helpers.contDiffAt_inverseChartPullback_determinantForm
    C i a hz).differentiableAt (by simp)
  have hβ := (contDiffAt_inverseChartPullback_realOneForm b a hz.1).differentiableAt (by simp)
  change fderiv ℝ (fun y => inverseChartPullback (DeterminantConnection4.determinantForm C i) a y +
      imaginaryInclusion.comp (inverseChartPullback b a y)) z _ _ -
    fderiv ℝ (fun y => inverseChartPullback (DeterminantConnection4.determinantForm C i) a y +
      imaginaryInclusion.comp (inverseChartPullback b a y)) z _ _ = _
  rw [exteriorDerivative_add_imaginary hα hβ]
  change determinantCurvatureCoordinates
      (inverseChartPullback (DeterminantConnection4.determinantForm C i) a)
      (chartMetricDirections4 g r a) z p + _ = _
  rw [BundleWeitzenbock4.determinantCurvatureCoordinates_eq_actual g r i a hz]
  rfl

variable [BoundarylessManifold I M]
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
    (C.baseSet i))

omit [I.Boundaryless] in
theorem inverseChartPullback_perturbedGeometricForms
    (b : SmoothRealOneForm (I := I) (M := M)) (i : ι) (a : M) :
    inverseChartPullback ((perturbedGeometricForms g q hmatch hq b).determinantForm i) a =
      perturbedDeterminantChartForm C b i a :=
  inverseChartPullback_addImaginary (BundleDiracComposition4.geometricForms g q hmatch hq) b i a

/-- Curvature of the actual perturbed connection on the same determinant
line is `F_ref + i db`, evaluated in its actual inverse-chart coefficient. -/
theorem perturbedDeterminantConnection_curvature
    (b : SmoothRealOneForm (I := I) (M := M)) (i : ι) (a : M) {z : E4}
    (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) (X Y : E4) (v : ℂ) :
    connectionFormCurvature
      (chartConnectionForm (perturbedGeometricForms g q hmatch hq b).determinantCovariantDerivative
        (C.determinantCore.localTriv i) (extChartAt I a).symm) z X Y v =
      (determinantChartCurvature C i (extChartAt I a).symm z X Y +
        Complex.I * (realExteriorDerivative (inverseChartPullback b a) z X Y : ℂ)) * v := by
  have heq : chartConnectionForm
      (perturbedGeometricForms g q hmatch hq b).determinantCovariantDerivative
      (C.determinantCore.localTriv i) (extChartAt I a).symm =ᶠ[𝓝 z]
      scalarOperatorForm (perturbedDeterminantChartForm C b i a) := by
    filter_upwards [(isOpen_metricChartFrameDomain (I := I) a (C.isOpen_baseSet i)).mem_nhds hz]
      with y hy
    rw [determinantCovariantDerivative_chartConnectionForm _ i a hy.2,
      inverseChartPullback_perturbedGeometricForms g q hmatch hq b i a]
  have hα := (BundleWeitzenbock4.Helpers.contDiffAt_inverseChartPullback_determinantForm
    C i a hz).differentiableAt (by simp)
  have hβ := (contDiffAt_inverseChartPullback_realOneForm b a hz.1).differentiableAt (by simp)
  rw [connectionFormCurvature, heq.fderiv_eq, heq.self_of_nhds]
  rw [← connectionFormCurvature, connectionFormCurvature_scalar
    ((contDiffAt_perturbedDeterminantChartForm b i a hz).differentiableAt (by simp))]
  change (fderiv ℝ (fun y => inverseChartPullback (DeterminantConnection4.determinantForm C i) a y +
      imaginaryInclusion.comp (inverseChartPullback b a y)) z X Y -
    fderiv ℝ (fun y => inverseChartPullback (DeterminantConnection4.determinantForm C i) a y +
      imaginaryInclusion.comp (inverseChartPullback b a y)) z Y X) * v = _
  rw [exteriorDerivative_add_imaginary hα hβ]
  have hd : fderiv ℝ (inverseChartPullback (DeterminantConnection4.determinantForm C i) a) z =
      fderiv ℝ (determinantChartForm C i (extChartAt I a).symm) z :=
    (BundleWeitzenbock4.Helpers.inverseChartPullback_determinantForm_eventuallyEq C i a hz).fderiv_eq
  rw [hd]
  rfl


/-- The original perturbed spin connection pulls back to the genuine
metric-chart connection with the actual perturbed determinant coefficient. -/
theorem matrixConnectionPullback_perturbed_eq
    (b : SmoothRealOneForm (I := I) (M := M)) (i : ι) (a : M) {z : E4}
    (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    matrixConnectionPullback (perturbedGeometricForms g q hmatch hq b) i a z =
      chartMetricSpinConnection4 g (q i) a (perturbedDeterminantChartForm C b i a) z := by
  let A := perturbedGeometricForms g q hmatch hq b
  have hT : inverseChartPullback (A.tangentForm i) a z =
      chartMetricTangentConnection4 g (q i) a z :=
    inverseChartPullback_leviCivitaCartanForm g (q i) a hz.1
      (fun u => ((hq i u).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hz.2)).of_le (by simp))
  rw [matrixConnectionPullback_eq, inverseChartPullback_perturbedGeometricForms g q hmatch hq b i a]
  change tangentSpinConnection (inverseChartPullback (A.tangentForm i) a)
      (perturbedDeterminantChartForm C b i a) z = _
  unfold chartMetricSpinConnection4 tangentSpinConnection spinConnection spinCoefficientForm rotationConnection
  rw [hT]

set_option backward.isDefEq.respectTransparency false in
/-- The actual positive square for the smooth determinant perturbation has
curvature `F_ref + i db` and the exact determinant Clifford coefficient one
half, on the original bundle and with its actual perturbed Hessian trace. -/
theorem perturbedDiracMinusPlus_weitzenbock_chart
    (b : SmoothRealOneForm (I := I) (M := M))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    let A := perturbedGeometricForms g q hmatch hq b
    let x := (extChartAt I a).symm z
    ((C.positiveCore.localTriv i ⟨x,
      bundleDiracMinus A g q (bundleDiracPlus A g q s) x⟩).2 : SpinorFiber) =
      ((C.positiveCore.localTriv i ⟨x, positiveConnectionLaplacian A g s x⟩).2 : SpinorFiber) +
        ((metricScalarAt g x : ℂ) / 4) •
          (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s x : SpinorFiber) +
        (1 / 2 : ℂ) • matrixAction (twoFormClifford
          (fun p => BundleWeitzenbock4.determinantCurvatureInFrame (C := C) g (q i) i a z p +
            Complex.I * (perturbationExteriorDerivativeInFrame g (q i) b a z p : ℂ)))
          (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s x : SpinorFiber) := by
  let A := perturbedGeometricForms g q hmatch hq b
  let R := perturbedGeometricForms_regularity g q hmatch hq b
  let α := perturbedDeterminantChartForm C b i a
  let S : E4 → SpinorFiber := fun y => (coreChartCoordinates (F := positiveSpinors)
    C.positiveRealCore i s ((extChartAt I a).symm y) : SpinorFiber)
  have hB : matrixConnectionPullback A i a =ᶠ[𝓝 z]
      chartMetricSpinConnection4 g (q i) a α := by
    filter_upwards [(isOpen_metricChartFrameDomain (I := I) a (C.isOpen_baseSet i)).mem_nhds hz]
      with y hy
    exact matrixConnectionPullback_perturbed_eq g q hmatch hq b i a hy
  have hD := (bundleDiracMinusPlus_inverseChart A g q hmatch R s i a hz).trans
    (GermHelpers.localFrameDirac_sq_germ_congr _ _ hB)
  have hL := (positiveConnectionLaplacian_inverseChart A g q R s i a hz
    (fun u => (hq i u).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hz.2))).trans
      (GermHelpers.frameConnectionLaplacian_coefficient_germ_congr _ _ _ hB)
  change ((C.positiveCore.localTriv i ⟨(extChartAt I a).symm z,
      positiveConnectionLaplacian A g s ((extChartAt I a).symm z)⟩).2 : SpinorFiber) =
    chartMetricSpinLaplacian4 g (q i) a α S z at hL
  have hα := (contDiffAt_perturbedDeterminantChartForm b i a hz).differentiableAt (by simp)
  have hs := (BundleWeitzenbock4.contDiffAt_positiveChartCoordinates s i a hz).of_le
    (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hW := chartMetricDirac4_sq_expanded g (q i) a (C.isOpen_baseSet i) (hq i) hz hα hs
  rw [determinantCurvatureCoordinates_perturbed g (q i) b i a hz, ← hL] at hW
  exact hD.trans hW

set_option backward.isDefEq.respectTransparency false in
/-- The actual negative square for the smooth determinant perturbation has
curvature `F_ref + i db` and the exact determinant Clifford coefficient one
half, on the original bundle and with its actual perturbed Hessian trace. -/
theorem perturbedDiracPlusMinus_weitzenbock_chart
    (b : SmoothRealOneForm (I := I) (M := M))
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    let A := perturbedGeometricForms g q hmatch hq b
    let x := (extChartAt I a).symm z
    ((C.negativeCore.localTriv i ⟨x,
      bundleDiracPlus A g q (bundleDiracMinus A g q s) x⟩).2 : SpinorFiber) =
      ((C.negativeCore.localTriv i ⟨x, negativeConnectionLaplacian A g s x⟩).2 : SpinorFiber) +
        ((metricScalarAt g x : ℂ) / 4) •
          (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s x : SpinorFiber) +
        (1 / 2 : ℂ) • matrixAction (twoFormClifford
          (fun p => BundleWeitzenbock4.determinantCurvatureInFrame (C := C) g (q i) i a z p +
            Complex.I * (perturbationExteriorDerivativeInFrame g (q i) b a z p : ℂ)))
          (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s x : SpinorFiber) := by
  let A := perturbedGeometricForms g q hmatch hq b
  let R := perturbedGeometricForms_regularity g q hmatch hq b
  let α := perturbedDeterminantChartForm C b i a
  let S : E4 → SpinorFiber := fun y => (coreChartCoordinates (F := negativeSpinors)
    C.negativeRealCore i s ((extChartAt I a).symm y) : SpinorFiber)
  have hB : matrixConnectionPullback A i a =ᶠ[𝓝 z]
      chartMetricSpinConnection4 g (q i) a α := by
    filter_upwards [(isOpen_metricChartFrameDomain (I := I) a (C.isOpen_baseSet i)).mem_nhds hz]
      with y hy
    exact matrixConnectionPullback_perturbed_eq g q hmatch hq b i a hy
  have hD := (bundleDiracPlusMinus_inverseChart A g q hmatch R s i a hz).trans
    (GermHelpers.localFrameDirac_sq_germ_congr _ _ hB)
  have hL := (negativeConnectionLaplacian_inverseChart A g q R s i a hz
    (fun u => (hq i u).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hz.2))).trans
      (GermHelpers.frameConnectionLaplacian_coefficient_germ_congr _ _ _ hB)
  change ((C.negativeCore.localTriv i ⟨(extChartAt I a).symm z,
      negativeConnectionLaplacian A g s ((extChartAt I a).symm z)⟩).2 : SpinorFiber) =
    chartMetricSpinLaplacian4 g (q i) a α S z at hL
  have hα := (contDiffAt_perturbedDeterminantChartForm b i a hz).differentiableAt (by simp)
  have hs := (BundleWeitzenbock4.contDiffAt_negativeChartCoordinates s i a hz).of_le
    (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hW := chartMetricDirac4_sq_expanded g (q i) a (C.isOpen_baseSet i) (hq i) hz hα hs
  rw [determinantCurvatureCoordinates_perturbed g (q i) b i a hz, ← hL] at hW
  exact hD.trans hW

set_option backward.isDefEq.respectTransparency false in
/-- The perturbed positive square at every manifold point, with the chosen
base and bundle charts fixed inside the actual derivative expressions. -/
theorem perturbedDiracMinusPlus_weitzenbock
    (b : SmoothRealOneForm (I := I) (M := M))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) (x : M) :
    let i := C.indexAt x
    let A := perturbedGeometricForms g q hmatch hq b
    ((C.positiveCore.localTriv i ⟨x,
      bundleDiracMinus A g q (bundleDiracPlus A g q s) x⟩).2 : SpinorFiber) =
      ((C.positiveCore.localTriv i ⟨x, positiveConnectionLaplacian A g s x⟩).2 : SpinorFiber) +
        ((metricScalarAt g x : ℂ) / 4) •
          (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s x : SpinorFiber) +
        (1 / 2 : ℂ) • matrixAction (twoFormClifford
          (fun p => BundleWeitzenbock4.determinantCurvatureInFrame (C := C) g (q i) i x (extChartAt I x x) p +
            Complex.I * (perturbationExteriorDerivativeInFrame g (q i) b x (extChartAt I x x) p : ℂ)))
          (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s x : SpinorFiber) := by
  have h := perturbedDiracMinusPlus_weitzenbock_chart g q hmatch hq b s (C.indexAt x) x
    (center_mem_metricChartFrameDomain (I := I) x (C.mem_baseSet_at x))
  have hc : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  dsimp only at h ⊢
  rw [hc] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The perturbed negative square at every manifold point, with the chosen
base and bundle charts fixed inside the actual derivative expressions. -/
theorem perturbedDiracPlusMinus_weitzenbock
    (b : SmoothRealOneForm (I := I) (M := M))
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) (x : M) :
    let i := C.indexAt x
    let A := perturbedGeometricForms g q hmatch hq b
    ((C.negativeCore.localTriv i ⟨x,
      bundleDiracPlus A g q (bundleDiracMinus A g q s) x⟩).2 : SpinorFiber) =
      ((C.negativeCore.localTriv i ⟨x, negativeConnectionLaplacian A g s x⟩).2 : SpinorFiber) +
        ((metricScalarAt g x : ℂ) / 4) •
          (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s x : SpinorFiber) +
        (1 / 2 : ℂ) • matrixAction (twoFormClifford
          (fun p => BundleWeitzenbock4.determinantCurvatureInFrame (C := C) g (q i) i x (extChartAt I x x) p +
            Complex.I * (perturbationExteriorDerivativeInFrame g (q i) b x (extChartAt I x x) p : ℂ)))
          (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s x : SpinorFiber) := by
  have h := perturbedDiracPlusMinus_weitzenbock_chart g q hmatch hq b s (C.indexAt x) x
    (center_mem_metricChartFrameDomain (I := I) x (C.mem_baseSet_at x))
  have hc : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  dsimp only at h ⊢
  rw [hc] at h
  exact h

end PerturbedCurvature
end
end IndexTheory.Index.Spin4.VariationWeitzenbock4
